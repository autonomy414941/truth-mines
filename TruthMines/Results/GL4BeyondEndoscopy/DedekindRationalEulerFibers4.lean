-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Grouping true Dedekind Euler factors by their rational prime -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Set
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Group the actual Dedekind product by the actual finite-prime
comap fibers. -/
theorem dedekindZeta_groupedRational4 (L : Type) [Field L] [NumberField L]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace ℚ =>
      ∏' w : (FinPlace.comap (algebraMap ℚ L)) ⁻¹' ({v} : Set (FinPlace ℚ)),
        (1-Artin.Dedekind.weight L s w.val.asIdeal)⁻¹) (dedekindZeta L s) := by
  let g := FinPlace.comap (algebraMap ℚ L)
  let f (w : FinPlace L) := (1-Artin.Dedekind.weight L s w.asIdeal)⁻¹
  have hp : HasProd f (dedekindZeta L s) := Artin.Dedekind.euler (K := L) hs
  have hσ := (Equiv.sigmaFiberEquiv g).hasProd_iff.mpr hp
  refine hσ.sigma ?_
  intro v
  let : Finite (g ⁻¹' ({v} : Set (FinPlace ℚ))) :=
    (FinPlace.finite_comap (algebraMap ℚ L) v).to_subtype
  let : Fintype (g ⁻¹' ({v} : Set (FinPlace ℚ))) := Fintype.ofFinite _
  change HasProd (fun w : g ⁻¹' ({v} : Set (FinPlace ℚ)) => f w.val) (∏' w : g ⁻¹' ({v} : Set (FinPlace ℚ)), f w.val)
  rw [tprod_fintype]
  exact hasProd_fintype _

end TruthMines.Results.GL4BeyondEndoscopy
