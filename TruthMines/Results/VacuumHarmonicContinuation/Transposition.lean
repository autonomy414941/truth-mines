module

public import TruthMines.Results.VacuumHarmonicContinuation.TensorStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exchanging the first two indices before differentiation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def transpose (A : Arr (r+2)) : Arr (r+2) := fun I =>
  A (Fin.cons (Fin.tail I 0) (Fin.cons (I 0) (Fin.tail (Fin.tail I))))

theorem transpose_head (A : Arr (r+2)) (i j : Idx) (I : Fin r → Idx) :
    transpose A (Fin.cons i (Fin.cons j I)) = A (Fin.cons j (Fin.cons i I)) := by
  simp only [transpose,Fin.cons_zero,Fin.tail_cons]

theorem slots_two_heads (G : Axes) (A : Arr (r+2)) (i j : Idx) (I : Fin r → Idx) :
    slots G A (Fin.cons i (Fin.cons j I)) =
      (∑ k, G i k * row (row A k) j I) +
      ((∑ k, G j k * row (row A i) k I) + slots G (row (row A i) j) I) := by
  rw [slots_cons,slots_cons]
  rfl

theorem slots_transpose (G : Axes) (A : Arr (r+2)) :
    slots G (transpose A) = transpose (slots G A) := by
  funext I
  suffices ∀ (a b : Idx) (K : Fin r → Idx),
      slots G (transpose A) (Fin.cons a (Fin.cons b K)) =
        transpose (slots G A) (Fin.cons a (Fin.cons b K)) by
    simpa only [Fin.cons_self_tail] using this (I 0) (Fin.tail I 0) (Fin.tail (Fin.tail I))
  intro a b K
  have hh (i j : Idx) : row (row (transpose A) i) j = row (row A j) i :=
    funext (transpose_head A i j)
  simp only [transpose_head,slots_two_heads,hh]
  ring

theorem Step.flip {A : Field (r+2)} {B : Arr (r+2)} (ha : Step g p d A B) :
    Step g p d (fun q => transpose (A q)) (transpose B) := by
  intro I
  rw [slots_transpose]
  exact ha _

def curl (A : Arr (r+2)) := A - transpose A

theorem curl_head (A : Arr (r+2)) (i j : Idx) (I : Fin r → Idx) :
    curl A (Fin.cons i (Fin.cons j I)) =
      A (Fin.cons i (Fin.cons j I)) - A (Fin.cons j (Fin.cons i I)) := by
  rw [curl,Pi.sub_apply,transpose_head]

theorem Step.alt {A : Field (r+2)} {B : Arr (r+2)} (ha : Step g p d A B) :
    Step g p d (fun q => curl (A q)) (curl B) := ha.sub ha.flip

theorem curl_add (A B : Arr (r+2)) : curl (A+B) = curl A + curl B := by
  funext I
  simp only [curl,transpose,Pi.sub_apply,Pi.add_apply]
  ring

theorem curl_rotate (G : Axes) (A : Arr (r+3)) (i : Idx) :
    curl (rotateHead G A i) =
      fun K => ∑ j, G i j * curl (row A j) K := by
  funext I
  simp only [curl,transpose,rotateHead,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
