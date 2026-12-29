module

public import TruthMines.Core.RingTheory.LocalHomological.Betti
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological


/-- The actual dual vector space, with the native coextension-of-scalars
module action `(r • φ)(x) = φ(x*r)`. For a finite-dimensional local
rational algebra with rational residue field, this is the canonical
module (the ordinary Matlis dual of the algebra). -/
def rationalDualModule (R : Type) [CommRing R] [Algebra ℚ R] : ModuleCat R :=
  (ModuleCat.coextendScalars (algebraMap ℚ R)).obj (ModuleCat.of ℚ ℚ)

/-- The actual local Tor Betti number of the rational coextension dual;
for finite-dimensional local rational algebras with residue ℚ this is the
canonical-module Betti number. -/
def rationalDualBetti (R : Type) [CommRing R] [Algebra ℚ R] [IsLocalRing R]
    (n : ℕ) : ℕ := betti R (rationalDualModule R) n

end TruthMines.Core.RingTheory.LocalHomological
