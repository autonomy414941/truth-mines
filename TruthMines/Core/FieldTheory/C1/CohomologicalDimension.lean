/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.BrauerTriviality
public import TruthMines.Core.Algebra.BrauerGroup.FieldDimensionCriterion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierPPrimary

/-!
# The cohomological dimension of C1 fields and Tsen's theorem

Gille–Szamuely, Proposition 6.2.3: C1 fields have cohomological
dimension at most one, at every prime. For primes different from the
characteristic, adjoining a primitive root has prime-to-p index and
the Kummer and Brauer theorems give the open-subgroup test. In the
characteristic prime, the Artin–Schreier result applies.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.FieldTheory.C1

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
variable (p : ℕ) [Fact p.Prime]

/-- Each finite separable extension of a C1 field has trivial
p-primary Brauer group. -/
theorem finiteExtensionBrauerPPrimaryTrivial_of_isC1Field (hK : IsC1Field K) :
    FiniteExtensionBrauerPPrimaryTrivial p K := by
  intro E _ _ _ _ x _
  exact (brauerGroup_subsingleton_of_isC1Field (hK.finiteExtension : IsC1Field E)).elim x 1

/-- The degree-two constant prime-order test for a C1 field follows
from the general finite-extension Brauer criterion. -/
theorem nativeConstantH2_subsingleton_of_isC1Field
    (hK : IsC1Field K) (hp : (p : L) ≠ 0) :
    Subsingleton (continuousCohomology 2
      (discreteTopRep (Rep.trivial ℤ (L ≃ₐ[K] L) (ZMod p)))) :=
  nativeConstantH2_subsingleton_of_finiteExtensionBrauer K L p
    (finiteExtensionBrauerPPrimaryTrivial_of_isC1Field K p hK) hp

/-- A C1 field has p-cohomological dimension at most one for every prime. -/
theorem hasPCohomologicalDimensionLE_of_isC1Field (hK : IsC1Field K) :
    HasPCohomologicalDimensionLE p (L ≃ₐ[K] L) 1 := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  by_cases hp : (p : L) = 0
  · letI : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    intro A hA ht q hq
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hq
    rw [hj]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      primaryGaloisCohomology_succ_succ_subsingleton p A hA ht j
  · exact hasPCohomologicalDimensionLE_of_finiteExtensionBrauer K L p
      (finiteExtensionBrauerPPrimaryTrivial_of_isC1Field K p hK) hp

/-- The cohomological form of Tsen's theorem, on the actual absolute
Galois group of any essentially finite-type transcendence-degree-one
extension of an algebraically closed field. -/
theorem hasPCohomologicalDimensionLE_of_trdeg_one (k F : Type)
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (h : Algebra.trdeg k F = 1) :
    HasPCohomologicalDimensionLE p (SeparableClosure F ≃ₐ[F] SeparableClosure F) 1 :=
  hasPCohomologicalDimensionLE_of_isC1Field F (SeparableClosure F) p
    (isC1Field_of_trdeg_one k F h)

/-- Tsen's cohomological theorem in the native function field model. -/
theorem hasPCohomologicalDimensionLE_functionField (k F : Type)
    [Field k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] :
    HasPCohomologicalDimensionLE p (SeparableClosure F ≃ₐ[F] SeparableClosure F) 1 :=
  hasPCohomologicalDimensionLE_of_isC1Field F (SeparableClosure F) p
    (isC1Field_functionField (K := k) (F := F))

end TruthMines.Core.FieldTheory.C1
