/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Decay

/-!
# Symmetry and realization of the projected section
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## The range of the projection is closed under the three row permutations
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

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

end

/-!
## Symmetrization stays in the range of the orthogonal projection
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

namespace Fourier

namespace Canonical

@[expose] public def jointValues (T : Weights → StratumValues) (A : Weights) : StratumValues :=
  fun s n => (6 : ℂ)⁻¹ * ∑ π : Perm, T (A.permute π) (rearrange π s) n

variable (T : Weights → StratumValues) (A : Weights)

public lemma average_range :
    average (fun a => assemble v (T a)) A = assemble v (jointValues T A) := by
  have ha := average_supported (F := fun a => assemble v (T a)) A
    (fun _ => assembled_support v _)
  have hb := assembled_support v (jointValues T A)
  funext x w y d
  by_cases h : x.integral ∧ (y,d) ∈ rectangle v x.b
  · obtain ⟨hi,hc⟩ := h
    obtain ⟨e,he,hn⟩ := stratum_exists v x w hi hc
    rw [average,assembled_value _ hi hc (mem_Icc.mp he).1 hn,jointValues]
    simp_rw [fun π => swapped_value π (T (A.permute π)) hi w hc (mem_Icc.mp he).1 hn]
    rw [← mul_sum,mul_left_comm]
  · have hz (g : Section v) (hu : supported v g) : g x w y d = 0 := by
      by_contra hn
      exact h ⟨(hu _ _ _ _ hn).1,in_box x hu hn⟩
    rw [hz _ ha,hz _ hb]

end Canonical

end Fourier

end

/-!
## The projected spherical section and its permutation average
-/

section

open Fourier.Canonical

@[expose] public def balanced (A : Weights) : Section v := project v (basic v A)

public lemma balanced_support (A : Weights) : supported v (balanced v A) :=
  assembled_support v _

public lemma balanced_smooth (A : Weights) : smooth v (balanced v A) :=
  assembled_smooth v _

public lemma balanced_spherical (A : Weights) : spherical v (balanced v A) :=
  assembled_spherical v _

public lemma balanced_standard (A : Weights) : standard v (balanced v A) :=
  projected_standard (basic_standard v A)

public lemma balanced_decay (A : Weights) : decay v (balanced v A) :=
  projected_decay v A

public lemma balanced_range (A : Weights) :
    ∃ C, average (balanced v) A = assemble v C :=
  ⟨_,average_range v (fun a => averageOf v (basic v a)) A⟩

end

end TruthMines.Results.TripleProductBasic
