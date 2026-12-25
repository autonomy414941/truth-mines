/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ProjectiveFaddeev
public import Mathlib.FieldTheory.Perfect

/-! Faddeev's split-exact residue sequence over arbitrary perfect
fields, using the actual algebraic closure as the constant Galois
extension. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation
open scoped RatFunc DirectSum
open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.FieldTheory.RationalFunction

variable (K : Type) [Field K] [PerfectField K]
local instance : IsGalois K (AlgebraicClosure K) := ⟨⟩

/-- The true Faddeev direct-sum decomposition over a perfect base
field. Every index is a closed point of the affine line, equivalently
a monic irreducible polynomial. Its summand is the genuine continuous
character group of the corresponding residue field. -/
def perfectFieldAffineFaddeevEquiv :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) ≃+
      Additive (_root_.BrauerGroup.{0,0} K) ×
        (⨁ c : ConjRootClass K (AlgebraicClosure K), closedPointResidueCohomology c) :=
  affineFaddeevAddEquiv K (AlgebraicClosure K)

/-- Faddeev's split exact sequence with actual Brauer scalar extension
and all finite closed-point residues over every perfect field. -/
theorem perfectFieldAffineFaddeev_exact :
    Function.Injective ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive) ∧
    Function.Exact ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive)
      (affineFaddeevResidueMap K (AlgebraicClosure K)) ∧
    Function.Surjective (affineFaddeevResidueMap K (AlgebraicClosure K)) :=
  affineFaddeev_exact K (AlgebraicClosure K)

theorem perfectFieldAffineFaddeev_baseChange
    (x : Additive (_root_.BrauerGroup.{0,0} K)) :
    perfectFieldAffineFaddeevEquiv K (Additive.ofMul (brauerBaseChange (K := K) (L := RatFunc K) x.toMul)) =
      (x,0) :=
  affineFaddeevAddEquiv_baseChange K (AlgebraicClosure K) x

/-- The direct-sum decomposition with each closed-point character
group written over the actual residue field itself. -/
def perfectFieldFaddeevResidueFieldEquiv :
    Additive (_root_.BrauerGroup.{0,0} (RatFunc K)) ≃+
      Additive (_root_.BrauerGroup.{0,0} K) ×
        (⨁ c : ConjRootClass K (AlgebraicClosure K),
          (continuousCohomology 1 (discreteTopRep
            (Rep.trivial IntRing0 (Gal(AlgebraicClosure K/closedPointResidueField c)) (AddCircle (1:ℚ)))) : Type)) :=
  (perfectFieldAffineFaddeevEquiv K).trans
    ((AddEquiv.refl _).prodCongr (DirectSum.congrAddEquiv closedPointResidueFieldCohomologyEquiv))

/-- The full projective character sequence over an arbitrary perfect
field, with corestriction calculated by the canonical integer model. -/
theorem perfectFieldProjectiveFaddeev_exact :
    Function.Exact ((brauerBaseChange (K := K) (L := RatFunc K)).toAdditive)
      (projectiveFaddeevCharacterResidueMap (K := K) (L := AlgebraicClosure K)) ∧
    Function.Exact (projectiveFaddeevCharacterResidueMap (K := K) (L := AlgebraicClosure K))
      (projectiveFaddeevCharacterTransferMap (K := K) (L := AlgebraicClosure K)) ∧
    Function.Surjective (projectiveFaddeevCharacterTransferMap (K := K) (L := AlgebraicClosure K)) :=
  projectiveFaddeevCharacter_exact (K := K) (L := AlgebraicClosure K)

end TruthMines.Core.FieldTheory.RationalFunction
