module

public import TruthMines.Results.SparseFractions.Independence
public import TruthMines.Results.SparseFractions.Necessity
public import TruthMines.Results.SparseFractions.Complexity
public import TruthMines.Results.ContinuedFractions.Disjoint
public import TruthMines.Core.FieldTheory.LinearDisjointIndependence

/-!
# Exact criteria for joint algebraic independence

The positions u(n) may carry arbitrary bounded positive digits. With
ones elsewhere, algebraic independence is equivalent to the words
having pairwise different tails and none eventually constant. This
holds over the rationals, over the curve-period field and separately
over the strict E-value field, even after algebraic extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.ContinuedFractions
open Filter Finset
open scoped Classical Topology

open TruthMines.Core.NumberTheory.Transcendence TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

variable {I : Type} {a : ℤ} {u : ℕ → ℕ} {d : I → ℕ → ℤ}

theorem independent_iff (ha : 1 ≤ a) (hu : Grid u) (hd : ∀ i, Sparse u a (d i))
    (hr : ∀ n i j, d i n + d j n = 2*a → d i n = d j n) :
    AlgebraicIndependent ℚ (fun i => value (d i)) ↔ DistinctTails a d :=
  ⟨distinct_of_independent ha (fun i => (hd i).bounded),
    fun h => independent ha hu hd hr h.1 h.2⟩

private theorem positive_column (hd : ∀ i, Sparse u 1 (d i)) (n : ℕ) (i j : I)
    (h : d i n + d j n = 2*1) : d i n = d j n := by
  obtain ⟨_,hi⟩ := (hd i).bounded
  obtain ⟨_,hj⟩ := (hd j).bounded
  have := (hi n).1
  have := (hj n).1
  omega

/-- No bound on family size or frequency of distinguishing digits. -/
theorem one_iff (hu : Grid u) (hd : ∀ i, Sparse u 1 (d i)) :
    AlgebraicIndependent ℚ (fun i => value (d i)) ↔ DistinctTails 1 d :=
  independent_iff le_rfl hu hd (positive_column hd)

theorem over_of_linear {K : IntermediateField qbar ℂ} (hK : ProductField K)
    (hd : ∀ i, ∃ b, Alphabet (d i) b) (hc : ∀ i, TruthMines.Core.NumberTheory.ContinuedFractions.LinearComplexity (d i)) :
    AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) ↔
      AlgebraicIndependent ℚ (fun i => value (d i)) := by
  let f := Complex.ofRealHom.toRatAlgHom
  constructor
  · intro h
    exact AlgebraicIndependent.of_comp f
      (h.restrictScalars (algebraMap ℚ K.acl).injective)
  · intro h
    have hm (i : I) : (value (d i) : ℂ) ∈ fractionField := by
      obtain ⟨b,hb⟩ := hd i
      exact IntermediateField.subset_adjoin qbar _ ⟨d i,b,hb,hc i,rfl⟩
    refine TruthMines.Core.FieldTheory.algebraicIndependent_of_disjoint (ContinuedFractions.disjoint hK)
      (fun i => ?_) (h.map' f.injective).algebraicClosure
    exact (le_sup_left.trans (IntermediateField.le_acl _)) (hm i)

theorem over_iff {K : IntermediateField qbar ℂ} (hK : ProductField K)
    (ha : 1 ≤ a) (hu : Grid u) (hd : ∀ i, Sparse u a (d i))
    (hr : ∀ n i j, d i n + d j n = 2*a → d i n = d j n) :
    AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) ↔ DistinctTails a d := by
  rw [← independent_iff ha hu hd hr]
  exact over_of_linear hK (fun i => (hd i).bounded) (fun i => sparse_complexity hu (hd i))

/-- The criterion over the relative algebraic closure of the curve-period field. -/
theorem curve_iff (hu : Grid u) (hd : ∀ i, Sparse u 1 (d i)) :
    AlgebraicIndependent Curves.periodField.acl (fun i => (value (d i) : ℂ)) ↔
      DistinctTails 1 d :=
  over_iff curve_product le_rfl hu hd (positive_column hd)

/-- The criterion over the relative algebraic closure of the strict E-value field. -/
theorem e_iff (hu : Grid u) (hd : ∀ i, Sparse u 1 (d i)) :
    AlgebraicIndependent EFunctions.eExtension.acl (fun i => (value (d i) : ℂ)) ↔
      DistinctTails 1 d :=
  over_iff EFunctions.product_field le_rfl hu hd (positive_column hd)

end TruthMines.SparseFractions
