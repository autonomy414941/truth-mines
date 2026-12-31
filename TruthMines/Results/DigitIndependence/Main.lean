module

public import TruthMines.Results.DigitIndependence.Family

/-!
# Algebraic independence of low-complexity numbers in independent bases

One entry may be Liouville and need only have a bounded complexity
ratio along a subsequence. The other entries have finite irrationality
exponent and linear block complexity. The result holds over the curve
periods and also over the field of strict E-values.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases MahlerPeriods PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open scoped Classical

open Core.Combinatorics.Words

open IntermediateField

variable {I : Type} {a : I → ℕ} {x : I → ℝ} {K : IntermediateField qbar ℂ}

/-- One possibly Liouville entry with a subsequential bound. -/
theorem one_exception (hK : ProductField K) (ha : ∀ i, 1 < a i)
    (hi : Pairwise fun i j => Independent (a i) (a j)) (hx : ∀ i, Irrational (x i))
    (j : I) (hj : ¬ Tendsto (fun n : ℕ => (complexity (a j) (x j) n : ℝ) / n) atTop atTop)
    (hn : ∀ i, i ≠ j → ¬ Liouville (x i))
    (hw : ∀ i, i ≠ j → ∃ k, LinearBound (a i) (x i) k) :
    AlgebraicIndependent K (fun i => (x i : ℂ)) := by
  obtain ⟨B,hB⟩ := few_words_of_not_growth (ha j) hj
  obtain ⟨σ,hs⟩ := sampling_of_frequently hB
  have ht : Transcendental K (x j : ℂ) := fun h =>
    hj (TruthMines.MahlerPeriods.ProductField.complexity_growth hK (ha j) (hx j) h)
  refine algebraicIndependent_of_set_of_finite {j}
    ((algebraicIndependent_singleton_iff (⟨j,rfl⟩ : ({j} : Set I))).mpr ht) ?_
  intro t _ _ i hij hit
  obtain ⟨k,hk⟩ := hw i hij
  have hS : ∀ y ∈ x '' t, ∃ b, 1 < b ∧ Independent (a i) b ∧ Sampled b y := by
    rintro _ ⟨l,hl,rfl⟩
    refine ⟨a l,ha l,hi (fun h => hit (h.symm ▸ hl)),?_⟩
    by_cases h : l = j
    · subst l
      exact ⟨B,hs⟩
    obtain ⟨m,hm⟩ := hw l h
    exact sampled hm
  have he := relative hK (ha i) (hx i) (hn i hij) hk hS
  rw [Set.image_image] at he
  exact transcendental_adjoin_iff.mp he

/-- Relative independence over all curve periods and all digit numbers
of linear complexity in bases independent of the chosen bases. -/
theorem over_periods (ha : ∀ i, 1 < a i)
    (hi : Pairwise fun i j => Independent (a i) (a j)) (hx : ∀ i, Irrational (x i))
    (hn : ∀ i, ¬ Liouville (x i)) (hw : ∀ i, ∃ k, LinearBound (a i) (x i) k) :
    AlgebraicIndependent (generated Curves.periodField (otherBases a)) (fun i => (x i : ℂ)) :=
  over_other_bases ContinuedFractions.curve_product ha hi hx hn hw

/-- The same relative independence with strict E-values as constants. -/
theorem over_e_values (ha : ∀ i, 1 < a i)
    (hi : Pairwise fun i j => Independent (a i) (a j)) (hx : ∀ i, Irrational (x i))
    (hn : ∀ i, ¬ Liouville (x i)) (hw : ∀ i, ∃ k, LinearBound (a i) (x i) k) :
    AlgebraicIndependent (generated EFunctions.eExtension (otherBases a)) (fun i => (x i : ℂ)) :=
  over_other_bases EFunctions.product_field ha hi hx hn hw

end TruthMines.DigitIndependence
