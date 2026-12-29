module

public import TruthMines.Core.RingTheory.LocalHomological.RationalDualModule
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open TruthMines.Core.RingTheory.LocalHomological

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
    1 < rationalDualBetti R 0 ∧ 1 < rationalDualBetti S 0 ∧
    (∀ i ≤ N, rationalDualBetti R i = rationalDualBetti S i) ∧
    rationalDualBetti R (N+1) ≠ rationalDualBetti S (N+1)

end TruthMines.Results.CanonicalBettiPrefix
