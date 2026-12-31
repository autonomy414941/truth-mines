module

public import TruthMines.Results.FourierCritical.Pattern

/-!
# Simultaneous choice of the pairs in the layers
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

variable {d N : ℕ} [NeZero d] {p q E : ℝ} {U : ℕ → Pair d}

structure Packed (U : ℕ → Pair d) (p q E : ℝ) (N : ℕ) : Prop
    extends Grid p (loss d) q E N where
  placed : ∀ i < N, Placed (U i) (Sharp.spacing d ⌈p⌉₊ * meshSize p (loss d) q E i)
  fourier : ∀ i < N, ∀ ξ, ‖(U i).diff ξ‖ ≤ 4 * meshSize p (loss d) q E i ^ loss d *
    min 1 ((meshSize p (loss d) q E i * ‖ξ‖)^(⌈p⌉₊+1))

theorem pack (G : Grid p (loss d) q E N) : ∃ U : ℕ → Pair d, Packed U p q E N := by
  obtain ⟨U,h⟩ := choose_pattern d G.hp G.size_pos (fun _ hi => G.size_le hi) G.grow
  exact ⟨U,G,h.placed,h.fourier⟩

namespace Packed

variable (h : Packed U p q E N)
include h

omit [NeZero d] in
lemma pattern : Pattern U p (meshSize p (loss d) q E) N :=
  ⟨h.hp,h.size_pos,fun _ hi => h.size_le hi,h.grow,h.placed,h.fourier⟩

omit [NeZero d] in
lemma left : Bounded (fun i => (U i).l) N := h.pattern.left

omit [NeZero d] in
lemma right : Bounded (fun i => (U i).r) N := h.pattern.right

lemma separation_le {i : ℕ} (hi : i < N) :
    Sharp.spacing d ⌈p⌉₊ * physical p (loss d) q E i ≤ radius i :=
  h.pattern.separation_le hi

end Packed

end Examples

end TruthMines.FourierCritical
