module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TruthMines.Core.NumberTheory.Arith.Adele.Defs

/-!
# Local matrix groups for the automorphic theory of GL(n)

We use Mathlib's general linear group and the existing arithmetic finite places
and adele ring. The integer subgroup is the image of the general linear group
over the valuation ring, not the group of invertible field matrices whose
entries alone happen to be integral.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix

variable {F : Type*} [Field F]

/-- The standard upper triangular Borel in the general linear group. -/
def upperBorel (n : ℕ) : Subgroup (GeneralLinearGroup (Fin n) F) :=
  (Matrix.blockTriangularSubsemiring F (id : Fin n → Fin n)).toSubmonoid.units

/-- The embedded integer matrix group for a subring of a field. -/
def integralSubgroup (n : ℕ) (R : Subring F) :
    Subgroup (GeneralLinearGroup (Fin n) F) :=
  (GeneralLinearGroup.map R.subtype).range

/-- The Iwasawa statement with the upper triangular Borel on the left. -/
def IwasawaDecomposition (n : ℕ) (O : ValuationSubring F) : Prop :=
  ∀ g : GeneralLinearGroup (Fin n) F,
    ∃ b ∈ upperBorel (F := F) n, ∃ k : GeneralLinearGroup (Fin n) O,
      g = b * GeneralLinearGroup.map O.toSubring.subtype k

open NumberField
open TruthMines.Core.NumberTheory.Arith

variable (n : ℕ) (K : Type*) [Field K] [NumberField K]

/-- The general linear group on Core's existing adele ring. -/
abbrev AdelicGL := GeneralLinearGroup (Fin n) (Adele K)

variable {K} (v : FinPlace K)

/-- The general linear group on the existing completion at a finite place. -/
abbrev FinitePlaceGL := GeneralLinearGroup (Fin n) (Place.fin v).Completion

/-- The subgroup over the same finite-place integer ring used for adeles. -/
def finitePlaceIntegralSubgroup : Subgroup (FinitePlaceGL n v) :=
  integralSubgroup n (Place.fin v).subring

/-- The local component of an adelic matrix. -/
def finitePlaceEval : AdelicGL n K →* FinitePlaceGL n v :=
  GeneralLinearGroup.map (Adele.eval (Place.fin v)).toRingHom

end TruthMines.Core.NumberTheory.Automorphic
