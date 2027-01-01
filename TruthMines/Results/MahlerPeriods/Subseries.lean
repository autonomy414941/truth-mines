module

public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Results.MahlerPeriods.SparseIndependence
public import TruthMines.Results.MahlerPeriods.SparseApproximation
public import TruthMines.Results.MahlerPeriods.MahlerField
public import TruthMines.Results.MahlerPeriods.LogErrorsField
public import TruthMines.Core.FieldTheory.LinearDisjointIndependence

/-!
# Algebraic independence of sparse expansions over curve periods

We may keep arbitrarily chosen terms in each series. Disjointness
from periods allows all bases, arguments and choices at once. For a
fixed base and argument 1/b, disjoint infinite supports yield explicit
algebraically independent families.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence

theorem lacunaryField_finite_le [Sampling] : lacunaryField ≤ finiteApproximationField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨q, a, A, hq, ha, rfl⟩
  exact (Gaps.subseries_finite hq ha A).mem

theorem lacunaryField_le [Sampling] : lacunaryField ≤ approximationField :=
  lacunaryField_finite_le.trans finiteApproximationField_le

/-- All three classes can be adjoined simultaneously, with independent
choices of bases and arguments. -/
theorem combinedField_linearDisjoint : combinedField.LinearDisjoint Curves.periodField := by
  exact with_logErrorsField fun _ => sup_le mahlerField_le lacunaryField_le

variable {q b : ℕ}

theorem sparseValue_mem (hq : 1 < q) (hb : 1 < b) (A : Set ℕ) :
    sparseValue q b A ∈ lacunaryField := by
  have h : ((b : qbar) : ℂ) = (b : ℂ) := map_natCast qbar.val b
  apply IntermediateField.subset_adjoin
  refine ⟨q, (b : qbar)⁻¹, A, hq, ?_, ?_⟩
  · simpa only [IntermediateField.coe_inv, h]
      using Gaps.norm_inv_lt_one hb
  · simp only [sparseValue, IntermediateField.coe_inv, h]

/-- Every family of disjoint infinite subseries of the Fredholm series
at 1/b is algebraically independent over the field of curve periods. -/
theorem sparseValue_algebraicIndependent (hq : 1 < q) (hb : 1 < b)
    {I : Type} {A : I → Set ℕ} (hi : ∀ i, (A i).Infinite)
    (ha : Pairwise fun i j => Disjoint (A i) (A j)) :
    AlgebraicIndependent Curves.periodField (fun i => sparseValue q b (A i)) :=
  TruthMines.Core.FieldTheory.algebraicIndependent_of_disjoint combinedField_linearDisjoint
    (fun i => (show lacunaryField ≤ combinedField from le_sup_right.trans le_sup_left)
      (sparseValue_mem hq hb (A i))) (Gaps.independent hq hb hi ha)

theorem sparseValue_transcendental (hq : 1 < q) (hb : 1 < b)
    {A : Set ℕ} (h : A.Infinite) : Transcendental Curves.periodField (sparseValue q b A) :=
  (sparseValue_algebraicIndependent hq hb (A := fun _ : Unit => A)
    (fun _ => h) (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)).transcendental ()

end TruthMines.MahlerPeriods
