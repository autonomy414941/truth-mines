/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projection
public import TruthMines.Results.TripleProductBasic.Average

/-!
# The range of the projection is closed under the three row permutations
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

@[expose] public def rearrange (π : Perm) (s : Label) : Label :=
  ⟨s.u ∘ π,s.tail ∘ π,s.k ∘ π⟩

variable {v} (π : Perm)

public lemma size_comp (a : Orders) : size (a ∘ π) = size a := Equiv.sum_comp π a

public lemma rearrange_label (x : Base) :
    label (x.permute π) = rearrange π (label x) := by
  simp only [label,Base.permute,rearrange,size_comp]
  rfl

public lemma swapped_index (x : Base) : index (x.permute π) = index x := by
  simp only [index,Base.permute,size_comp]

public lemma swapped_integral {x : Base} :
    (x.permute π).integral ↔ x.integral := by
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := π.surjective i
    exact h j
  · exact fun h i => h (π i)

public lemma swapped_lower {x : Base} (hi : x.integral) :
    lower (label (x.permute π)) = lower (label x) := by
  have hj := (swapped_integral π).mpr hi
  apply le_antisymm
  · rw [lower_iff hj]
    intro i
    simp only [Base.permute,size_comp,Function.comp_apply]
    exact (lower_iff hi).mp le_rfl (π i)
  · rw [lower_iff hi]
    intro i
    obtain ⟨j,rfl⟩ := π.surjective i
    simpa only [Base.permute,size_comp,Function.comp_apply] using
      (lower_iff hj).mp le_rfl j

public lemma swapped_box (x : Base) (y : Triple v) (d : LocalField v) :
    (y ∘ π,d) ∈ rectangle v (x.permute π).b ↔ (y,d) ∈ rectangle v x.b := by
  rw [rectangle_mem,rectangle_mem]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := π.surjective i
    exact h j
  · exact fun h i => h (π i)

public lemma swapped_stratum {x : Base} (hi : x.integral) (w : Angles v) (y : Triple v)
    (d : LocalField v) (n : ℤ) :
    (y ∘ π,d) ∈ stratum v (x.permute π) (w ∘ π) n ↔ (y,d) ∈ stratum v x w n := by
  have hw (m : ℤ) :
      (y ∘ π,d) ∈ window v (x.permute π) (w ∘ π) m ↔ (y,d) ∈ window v x w m := by
    simp only [in_window,permute_joint,orderAt]
    rw [show size (x.permute π).T = size x.T from size_comp π _]
  unfold stratum
  rw [swapped_lower π hi]
  split
  · exact hw n
  · exact and_congr (hw n) (not_congr (hw (n-1)))

public lemma swapped_value (C : StratumValues) {x : Base} (hi : x.integral)
    (w : Angles v) {y : Triple v} {d : LocalField v} (hc : (y,d) ∈ rectangle v x.b)
    {e : ℤ} (hn : lower (label x) ≤ e) (he : (y,d) ∈ stratum v x w e) :
    pull π (assemble v C) x w y d = (factor v x)⁻¹ * C (rearrange π (label x)) e := by
  rw [pull,assembled_value C ((swapped_integral π).mpr hi) ((swapped_box π x y d).mpr hc)
    (by rw [swapped_lower π hi]; exact hn) ((swapped_stratum π hi w y d e).mpr he),
    factor,factor,swapped_index,rearrange_label]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
