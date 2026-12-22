import CasselsPAdicLiftBarOrderScratch
import CasselsBarH2CarryClassScratch
import CasselsPAdicRelativeInflationImagesScratch

open Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedFrobeniusGeneratorScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsPAdicRelativeInflationImagesScratch
open CasselsUnramifiedRationalInvariantScratch CasselsRelativeLocalCharacterScratch
open CasselsPAdicLiftBarOrderScratch CasselsBarH2InvariantScratch
open CasselsBarH2CarryClassScratch CasselsCyclicCarryScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicBarInvariantValueScratch

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F]
variable (R : RStage p) [Finite R]

abbrev liftDegree : ℕ := Module.finrank F (relativeResidueLiftStage p F R)

abbrev liftUnitRep := Rep.ofAlgebraAutOnUnits F (relativeResidueLiftStage p F R)

theorem liftDegree_pos : 0 < liftDegree p F R := by
  let := relativeLift_finiteDimensional p F R
  exact Module.finrank_pos

theorem liftGroup_card :
    Nat.card Gal(relativeResidueLiftStage p F R/F) = liftDegree p F R := by
  let := relativeLift_finiteDimensional p F R
  let := relativeResidueLiftStage_isGalois p F R
  exact IsGalois.card_aut_eq_finrank _ _

theorem liftArithmeticGenerator_pow (s : F.fixingSubgroup) :
    arithmeticLiftGenerator p F R s ^ liftDegree p F R = 1 :=
  (liftGroup_card p F R) ▸ pow_card_eq_one'

variable (π : integers F) (hπ : Irreducible π) (s : F.fixingSubgroup)

/-- Rational-valued local invariant computed by the actual oriented
inhomogeneous cocycle on a finite unramified stage. -/
def liftBarInvariant : relativeH2 F (relativeResidueLiftStage p F R) →+ rationalModIntegers :=
  let : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  barH2Invariant (liftUnitRep p F R) (arithmeticLiftGenerator p F R s) (liftDegree p F R)
    (liftArithmeticGenerator_pow p F R s) (liftBarOrder p F R π hπ)
    (liftBarOrder_invariant p F R π hπ)

abbrev liftedBaseUniformizerUnit : liftUnitRep p F R :=
  Additive.ofMul (liftBaseUniformizerUnit p F R π hπ)

theorem liftedBaseUniformizerUnit_fixed (g : Gal(relativeResidueLiftStage p F R/F)) :
    (liftUnitRep p F R).ρ g (liftedBaseUniformizerUnit p F R π hπ) =
      liftedBaseUniformizerUnit p F R π hπ :=
  congrArg Additive.ofMul (Units.ext (g.commutes (π : F)))

variable [Finite (res F)] (hs : IsGeoFrob s.val (localResCard F))

def liftCyclicExponent :
    Gal(relativeResidueLiftStage p F R/F) →* Multiplicative (ZMod (liftDegree p F R)) :=
  let : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  cyclicExponent (arithmeticLiftGenerator p F R s) (liftArithmeticGenerator_pow p F R s)
    (arithmeticLiftGenerator_gen p F R s hs) (liftGroup_card p F R)

theorem liftCyclicExponent_on_arithmetic :
    liftCyclicExponent p F R s hs (arithmeticLiftGenerator p F R s) = Multiplicative.ofAdd 1 :=
  let : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  let : Finite Gal(relativeResidueLiftStage p F R/F) :=
    Nat.finite_of_card_ne_zero ((liftGroup_card p F R).trans_ne (liftDegree_pos p F R).ne')
  cyclicExponent_at_generator (arithmeticLiftGenerator p F R s) (liftArithmeticGenerator_pow p F R s)
    (arithmeticLiftGenerator_gen p F R s hs) (liftGroup_card p F R)

def liftUniformizerCarryClass : relativeH2 F (relativeResidueLiftStage p F R) :=
  let : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  H2π _ (carryCocycle (liftUnitRep p F R) (liftCyclicExponent p F R s hs)
    (liftedBaseUniformizerUnit p F R π hπ) (liftedBaseUniformizerUnit_fixed p F R π hπ))

theorem liftBarInvariant_positive_normalization :
    liftBarInvariant p F R π hπ s (liftUniformizerCarryClass p F R π hπ s hs) =
      rationalClass ((1 : ℚ) / (liftDegree p F R : ℚ)) :=
  let : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  barH2Invariant_of_carry (liftUnitRep p F R) (liftCyclicExponent p F R s hs)
    (liftedBaseUniformizerUnit p F R π hπ) (liftedBaseUniformizerUnit_fixed p F R π hπ)
    (arithmeticLiftGenerator p F R s) (liftCyclicExponent_on_arithmetic p F R s hs)
    (liftBarOrder p F R π hπ) (liftBarOrder_uniformizer_value p F R π hπ)
    (liftArithmeticGenerator_pow p F R s) (liftBarOrder_invariant p F R π hπ)

include hs in
theorem liftBarInvariant_injective : Function.Injective (liftBarInvariant p F R π hπ s) := by
  let : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  have h := barH2Valuation_bijective (liftUnitRep p F R) (liftCyclicExponent p F R s hs)
    (liftedBaseUniformizerUnit p F R π hπ) (liftedBaseUniformizerUnit_fixed p F R π hπ)
    (arithmeticLiftGenerator p F R s) (liftCyclicExponent_on_arithmetic p F R s hs)
    (liftBarOrder p F R π hπ) (liftBarOrder_uniformizer_value p F R π hπ)
    (liftArithmeticGenerator_pow p F R s) (liftBarOrder_invariant p F R π hπ)
    (relativeLift_cohomology_size p F R).2
  exact (finiteInvariantIntoRationalModIntegers_injective (liftDegree p F R)).comp h.1

#print axioms liftBarInvariant_positive_normalization
#print axioms liftBarInvariant_injective

end CasselsPAdicBarInvariantValueScratch
