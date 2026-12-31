module

public import TruthMines.Results.FourierCritical.Assembly

/-!
# Geometrically separated arrays of Fourier examples
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp

variable {d N : ℕ} [NeZero d] {p : ℝ} {r : ℕ → ℝ} {U : ℕ → Pair d}

/-- Only the physical mesh sizes need to grow geometrically.
The mass placed on each copy is specified separately. -/
structure Pattern (U : ℕ → Pair d) (p : ℝ) (r : ℕ → ℝ) (N : ℕ) : Prop where
  hp : 1 ≤ p
  pos : ∀ i, 0 < r i
  bound : ∀ i < N, r i ≤ 1
  grow : ∀ i, 2 * (radius i * r i) ≤ radius (i+1) * r (i+1)
  placed : ∀ i < N, Placed (U i) (Sharp.spacing d ⌈p⌉₊ * r i)
  fourier : ∀ i < N, ∀ ξ, ‖(U i).diff ξ‖ ≤ 4 * r i ^ loss d *
    min 1 ((r i * ‖ξ‖)^(⌈p⌉₊+1))

theorem choose_pattern (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hr : ∀ i, 0 < r i)
    (hb : ∀ i < N, r i ≤ 1) (hg : ∀ i, 2 * (radius i * r i) ≤ radius (i+1) * r (i+1)) :
    ∃ U : ℕ → Pair d, Pattern U p r N := by
  have he (i : ℕ) := Sharp.mesh d ⌈p⌉₊ (lt_min (hr i) one_pos) (min_le_right ..)
  choose U hU hF using he
  refine ⟨U,hp,hr,hb,hg,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [min_eq_left (hb i hi)] using hU i
  simpa only [min_eq_left (hb i hi)] using hF i

namespace Pattern

variable (h : Pattern U p r N)
include h

omit [NeZero d] in
lemma left : Bounded (fun i => (U i).l) N := fun i hi => (h.placed i hi).left

omit [NeZero d] in
lemma right : Bounded (fun i => (U i).r) N := fun i hi => (h.placed i hi).right

omit [NeZero d] in
lemma physical_pos (i : ℕ) : 0 < radius i * r i := mul_pos (radius_pos' _) (h.pos _)

lemma separation_le {i : ℕ} (hi : i < N) :
    Sharp.spacing d ⌈p⌉₊ * (radius i * r i) ≤ radius i := by
  have he : Sharp.spacing d ⌈p⌉₊ ≤ 1 :=
    (le_mul_of_one_le_left (Sharp.spacing_pos d ⌈p⌉₊).le (one_le_pow₀ (by norm_num))).trans
      (Sharp.spacing_small d ⌈p⌉₊)
  exact (mul_le_of_le_one_left (h.physical_pos i).le he).trans
    (mul_le_of_le_one_right (radius_pos' _).le (h.bound i hi))

end Pattern

end Examples

end TruthMines.FourierCritical
