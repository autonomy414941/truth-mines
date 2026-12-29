/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DegreeTest

/-!
# A finite identity of characters for every weighted degree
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

namespace Canonical

attribute [local instance] countable_base

@[expose] public def fullRoots (D : Roots) : Prop := ∀ i j, D i j ≠ 0

variable {v} {ξ : Scale v} {f g : Section v} {D : Roots}

public lemma block_zero (hf : Admissible f) (hg : Admissible g)
    (he : matched ξ f g) (hD : fullRoots D) (w : ℤ) :
    ∑ t ∈ blockAt w, testTerm ξ f g D t = 0 := by
  let α : Satake := fun i j => (Units.mk0 (D i j) (hD i j))⁻¹
  have hα (i j) : D i j = (α i j : ℂ)⁻¹ := by simp [α,Units.val_inv_eq_inv_val]
  obtain ⟨W,hw,h1⟩ := normalized_inputs v ξ α
  obtain ⟨a,ha,hc⟩ := circle_exists v D
  let d (t : Base × ℤ) := degreeAt t.1 t.2
  let c (t : Base × ℤ) := a ^ d t * testTerm ξ f g D t
  have hz (z : ℂ) (hz : ‖z‖ = 1) : HasSum (fun t => z ^ d t * c t) 0 := by
    have hn : z*a ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)) ha
    refine (he α W hw h1 (along D (z*a)) hα (hc z hz)).congr_fun fun t => ?_
    rw [test_term hf hg hw h1 hα hn (hc z hz),mul_zpow,mul_assoc]
  have ht (t : Base × ℤ) (hn : t ∉ blockAt w) (hd : d t = w) : c t = 0 := by
    have h : ¬active t := fun h => hn (mem_block.mpr ⟨h.1,h.2,hd⟩)
    simp [c,testTerm,h]
  have h := degree_zero d c hz w (blockAt w) (fun _ ht => (mem_block.mp ht).2.2) ht
  apply mul_left_cancel₀ (zpow_ne_zero w ha)
  rw [mul_zero,mul_sum,← h]
  apply sum_congr rfl
  intro t ht
  unfold c d
  rw [(mem_block.mp ht).2.2]

public lemma block_schurs (hf : Admissible f) (hg : Admissible g)
    (he : matched ξ f g) (hD : fullRoots D) (w : ℤ) :
    ∑ t ∈ blockAt w, schursAt D (rows (tag t).1 (tag t).2) * gapAt ξ f g t = 0 := by
  rw [← block_zero hf hg he hD w]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hi,hd,_⟩ := mem_block.mp ht
  rw [testTerm,ite_eq_left (show active t from ⟨hi,hd⟩)]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
