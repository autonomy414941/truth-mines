module

public import TruthMines.FourierCritical.Assembly

/-!
# Simultaneous choice of the pairs in the layers
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport

namespace Examples

open Sharp

variable {d N : ℕ} [NeZero d] {p q E : ℝ} {U : ℕ → Pair d}

structure Packed (U : ℕ → Pair d) (p q E : ℝ) (N : ℕ) : Prop
    extends Grid p (loss d) q E N where
  placed : ∀ i < N, Placed (U i) (Sharp.spacing d ⌈p⌉₊ * meshSize p (loss d) q E i)
  fourier : ∀ i < N, ∀ ξ, ‖(U i).diff ξ‖ ≤ 4 * meshSize p (loss d) q E i ^ loss d *
    min 1 ((meshSize p (loss d) q E i * ‖ξ‖)^(⌈p⌉₊+1))

theorem pack (G : Grid p (loss d) q E N) : ∃ U : ℕ → Pair d, Packed U p q E N := by
  have he (i : ℕ) := Sharp.mesh d ⌈p⌉₊
    (lt_min (G.size_pos i) one_pos) (min_le_right ..)
  choose U hU hF using he
  refine ⟨U,G,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [min_eq_left (G.size_le hi)] using hU i
  simpa only [min_eq_left (G.size_le hi)] using hF i

namespace Packed

variable (h : Packed U p q E N)
include h

omit [NeZero d] in
lemma left : Bounded (fun i => (U i).l) N := fun i hi => (h.placed i hi).left

omit [NeZero d] in
lemma right : Bounded (fun i => (U i).r) N := fun i hi => (h.placed i hi).right

lemma separation_le {i : ℕ} (hi : i < N) :
    Sharp.spacing d ⌈p⌉₊ * physical p (loss d) q E i ≤ radius i := by
  have he : Sharp.spacing d ⌈p⌉₊ ≤ 1 :=
    (le_mul_of_one_le_left (Sharp.spacing_pos d ⌈p⌉₊).le (one_le_pow₀ (by norm_num))).trans
      (Sharp.spacing_small d ⌈p⌉₊)
  exact (mul_le_of_le_one_left (h.physical_pos i).le he).trans
    (mul_le_of_le_one_right (radius_pos' _).le (h.size_le hi))

end Packed

end Examples

end TruthMines.FourierCritical
