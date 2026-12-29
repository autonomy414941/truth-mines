module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Length

@[expose] public section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological

open CategoryTheory IsLocalRing

/-- The native Tor length computing a local Betti number. For finite modules
over Noetherian local rings, the minimal-resolution comparison proves that
this length is finite. -/
noncomputable def bettiLength (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ∞ :=
  Module.length R
    (((CategoryTheory.Tor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R M))

/-- The Betti numbers over the residue field, expressed using the actual
module-category Tor functor. -/
noncomputable def betti (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ :=
  (bettiLength R M n).toNat

end TruthMines.Core.RingTheory.LocalHomological
