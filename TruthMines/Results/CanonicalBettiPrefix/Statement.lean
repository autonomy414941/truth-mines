module

public import TruthMines.Core.RingTheory.LocalHomological.Betti
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open TruthMines.Core.RingTheory.LocalHomological

/-- The actual dual vector space, with the native coextension-of-scalars
module action `(r • φ)(x) = φ(x*r)`. For a finite-dimensional local
rational algebra with rational residue field, this is the canonical
module (the ordinary Matlis dual of the algebra). -/
def canonicalModule (R : Type) [CommRing R] [Algebra ℚ R] : ModuleCat R :=
  (ModuleCat.coextendScalars (algebraMap ℚ R)).obj (ModuleCat.of ℚ ℚ)

/-- The actual local Tor Betti number of the canonical module. -/
def canonicalBetti (R : Type) [CommRing R] [Algebra ℚ R] [IsLocalRing R]
    (n : ℕ) : ℕ := betti R (canonicalModule R) n

/-- At every positive index, the preceding canonical-module Betti numbers
fail to determine the next one, even among finite-dimensional local
commutative ℚ-algebras with residue field ℚ. This answers the determination
part of Asgharzadeh's Problem 1.1 (arXiv:1912.10864v2). -/
def Claim.noDetermination : Prop :=
  ∀ N : ℕ, ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S)
    (_ : Algebra ℚ R) (_ : Algebra ℚ S)
    (_ : FiniteDimensional ℚ R) (_ : FiniteDimensional ℚ S)
    (_ : IsLocalRing R) (_ : IsLocalRing S)
    (ε : R →ₐ[ℚ] ℚ) (η : S →ₐ[ℚ] ℚ),
    RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal R ∧
    RingHom.ker η.toRingHom = IsLocalRing.maximalIdeal S ∧
    1 < canonicalBetti R 0 ∧ 1 < canonicalBetti S 0 ∧
    (∀ i ≤ N, canonicalBetti R i = canonicalBetti S i) ∧
    canonicalBetti R (N+1) ≠ canonicalBetti S (N+1)

end TruthMines.Results.CanonicalBettiPrefix
