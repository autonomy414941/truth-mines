/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke

/-!
# The native finite-place spherical double-coset support

The cosets xK in a double coset are taken in the actual finite-place matrix
group modulo the standard integral subgroup. No transversal or coset
finiteness is stipulated.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual cosets xK in a double coset, using the quotient by right multiplication. -/
def sphericalCosetSupport (v : Arith.FinPlace K) (a : FinitePlaceGL n v) :
    Set (FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v) :=
  doubleCosetSupport (finitePlaceIntegralSubgroup n v) a

/-- The standard integral subgroup is compact and open. -/
theorem sphericalCosetSupport_finite (v : Arith.FinPlace K) (a : FinitePlaceGL n v) :
    (sphericalCosetSupport v a).Finite :=
  doubleCosetSupport_finite_of_isCompact_isOpen (finitePlaceIntegralSubgroup n v) a
    (finitePlaceIntegralSubgroup_isCompact n v) (finitePlaceIntegralSubgroup_isOpen n v)

/-- The diagonal minuscule element with a uniformizer at precisely the
indices in `I`. It uses the fixed uniformizer of the existing place type. -/
def minusculeDiagonal (v : Arith.FinPlace K) (I : Finset (Fin n)) : FinitePlaceGL n v :=
  (diagonalInBorel (fun i => if i ∈ I then v.uniformizer else 1)).val

/-- The spherical double-coset operator evaluated at `g`, with the standard
integer subgroup of volume one. The representatives are chosen only from
the actual finite quotient, not supplied as mathematical hypotheses. -/
def sphericalDoubleCosetValue (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (α : Fin n → ℂˣ) (f : UnramifiedSphericalSpace v α) (g : FinitePlaceGL n v) : ℂ :=
  ∑ c ∈ (sphericalCosetSupport_finite v a).toFinset, f.valueAt v α (g * Quotient.out c)

end

end TruthMines.Core.NumberTheory.Automorphic
