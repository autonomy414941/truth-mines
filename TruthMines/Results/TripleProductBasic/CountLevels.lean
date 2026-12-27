/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.TermBound

/-!
# The twelve integral parameters in each saving range
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

@[expose] public def levelsAt (n : ℕ) : Finset Base :=
  let a := widths n
  ((a ×ˢ a) ×ˢ (a ×ˢ a)).image fun w => ⟨w.1.1,w.1.2,w.2.1,w.2.2⟩

public lemma level_count (n : ℕ) : (levelsAt n).card ≤ lengthBound n ^ 12 := by
  refine card_image_le.trans ?_
  simp only [card_product,widths_card]
  exact le_of_eq (by ring)

public lemma level_listed {x : Base} (hi : x.integral) : x ∈ levelsAt (saving x) := by
  have h (a : Orders) (ha : ∀ i, a i ≤ x.mass) : a ∈ widths (saving x) :=
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr ((ha i).trans_lt (saving_bound x))
  exact mem_image.mpr ⟨((x.T,x.κ),(x.a,x.b)),mem_product.mpr
    ⟨mem_product.mpr ⟨h _ fun i => (entries hi i).1,h _ fun i => (entries hi i).2.1⟩,
      mem_product.mpr ⟨h _ fun i => (entries hi i).2.2.1,h _ fun i => (entries hi i).2.2.2⟩⟩,rfl⟩

@[expose] public def packetCost (n : ℕ) : ℝ≥0∞ :=
  (lengthBound n ^ 12 : ℕ) • cellCost v n

variable {v} {f : Section v}

public lemma packet_le (hu : supported v f) (ht : standard v f) (hd : decay v f) (n : ℕ) :
    (∑' x, if saving x = n then term v f x else 0) ≤ packetCost v n := by
  have hs (x : Base) (hx : x ∉ levelsAt n) :
      (if saving x = n then term v f x else 0) = 0 := by
    split
    next he =>
      subst n
      by_contra hn
      exact hx (level_listed (cost_support hu hn))
    next => rfl
  rw [tsum_eq_sum hs]
  apply le_trans (b := ∑ _x ∈ levelsAt n, cellCost v n)
  · refine sum_le_sum fun x _ => ?_
    split
    next he => exact he ▸ term_le hu ht hd x
    next => exact bot_le
  rw [sum_const,packetCost,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (level_count n)) _

public lemma total_le (hu : supported v f) (ht : standard v f) (hd : decay v f) :
    (∑' x, term v f x) ≤ ∑' n, packetCost v n := by
  refine le_trans ?_ (ENNReal.tsum_le_tsum (packet_le hu ht hd))
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum fun x => by simp only [tsum_ite_eq',le_refl]

end Fourier

end TruthMines.Results.TripleProductBasic
