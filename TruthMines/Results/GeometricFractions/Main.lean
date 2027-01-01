module

public import TruthMines.Results.GeometricFractions.Independence
public import TruthMines.Results.GeometricFractions.Syndetic
public import TruthMines.Results.SparseFractions.Main

/-!
# Algebraic independence of bounded continued fractions on geometric grids

Each word has background a except at the indicated grid points.
Successive gaps grow by arbitrary integers from a bounded subset of
{2,3,…}. Changes from the background and pairwise distinctions are
required within bounded numbers of grid points, separately for each
index and pair. For a = 1 there is no further restriction on the letters.

The conclusion holds over the rationals, over the relative algebraic
closure of the curve-period field, and separately over the relative
algebraic closure of the strict E-value field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.Transcendence TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

variable {u : ℕ → ℕ} {a : ℤ} {I : Type} {d : I → ℕ → ℤ}

theorem Profile.over (s : Profile u a d) {K : IntermediateField qbar ℂ} (hK : ProductField K)
    (ha : 1 ≤ a) (hu : Spaced u) (hd : ∀ i, Sparse u a (d i)) :
    AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) :=
  (over_of_linear hK (fun i => (hd i).bounded) (fun i => hu.linear (hd i))).mpr
    (s.independent ha hu hd)

/-- The bounds on digits and separation need not be uniform in the index set. -/
theorem independent (ha : 1 ≤ a) (hu : Geometric u) (hd : ∀ i, Sparse u a (d i))
    (hl : ∀ n i, a ≤ d i (u n)) (hs : Separated u a d) :
    AlgebraicIndependent ℚ (fun i => value (d i)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  have he : Separated u a (fun i : t => d i) :=
    ⟨fun i => hs.active i,fun i j h => hs.separate i j (fun e => h (Subtype.ext e))⟩
  obtain ⟨s⟩ := he.profile hu (fun i => hd i) (fun n i => hl n i)
  exact s.independent_finite ha hu.spaced (fun i => hd i)

theorem over {K : IntermediateField qbar ℂ} (hK : ProductField K)
    (ha : 1 ≤ a) (hu : Geometric u) (hd : ∀ i, Sparse u a (d i))
    (hl : ∀ n i, a ≤ d i (u n)) (hs : Separated u a d) :
    AlgebraicIndependent K.acl (fun i => (value (d i) : ℂ)) :=
  (over_of_linear hK (fun i => (hd i).bounded) (fun i => hu.spaced.linear (hd i))).mpr
    (independent ha hu hd hl hs)

private theorem positive (hd : ∀ i, Sparse u 1 (d i)) (n : ℕ) (i : I) : 1 ≤ d i (u n) := by
  obtain ⟨_,hb⟩ := (hd i).bounded
  exact (hb _).1

theorem one (hu : Geometric u) (hd : ∀ i, Sparse u 1 (d i)) (hs : Separated u 1 d) :
    AlgebraicIndependent ℚ (fun i => value (d i)) :=
  independent le_rfl hu hd (positive hd) hs

theorem curve (hu : Geometric u) (hd : ∀ i, Sparse u 1 (d i)) (hs : Separated u 1 d) :
    AlgebraicIndependent Curves.periodField.acl (fun i => (value (d i) : ℂ)) :=
  over curve_product le_rfl hu hd (positive hd) hs

theorem e (hu : Geometric u) (hd : ∀ i, Sparse u 1 (d i)) (hs : Separated u 1 d) :
    AlgebraicIndependent EFunctions.eExtension.acl (fun i => (value (d i) : ℂ)) :=
  over EFunctions.product_field le_rfl hu hd (positive hd) hs

end TruthMines.GeometricFractions
