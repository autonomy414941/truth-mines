import CasselsCanonicalBrauerKernelScratch
import CasselsBrauerCompletionBaseChangeScratch
import CasselsLocalMatchedNormKernelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedCyclicBrauerKernelScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerSemilinearScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsFiniteTateCharacterScratch
open CasselsCanonicalBrauerKernelScratch CasselsRationalCircleTorsionScratch
open CasselsLocalMatchedNormKernelScratch
open MulAction

section PlaceGroup

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v)

theorem placeAutToGlobalAt_injective :
    letI := Place.mapAlgebra (algebraMap K L) h
    Function.Injective (placeAutToGlobalAt w v h) := by
  subst v
  letI := Place.mapAlgebra (algebraMap K L) (w := w) rfl
  let e := Place.stabilizerEquiv (K := K) (L := L) (w := w) rfl
  exact Subtype.val_injective.comp e.symm.injective

end PlaceGroup

section Pointed

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (χ : GalChar K) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace χ.H ι)
local notation "B" => Place.Completion v
local notation "T" => Place.Completion w
local notation "h" => completionsOver ι χ.le_H

/-- The original global character on the actual upper completion
over the base completion of the chosen place. -/
def pointedCutoutCharacter :
    letI := Place.mapAlgebra (inc χ.le_H) h
    Gal(T/B) →* qbarˣ :=
  letI := Place.mapAlgebra (inc χ.le_H) h
  (characterOnCutout χ).comp (placeAutToGlobalAt w v h)

theorem pointedCutoutCharacter_injective :
    letI := Place.mapAlgebra (inc χ.le_H) h
    Function.Injective (pointedCutoutCharacter χ ι) := by
  letI := Place.mapAlgebra (inc χ.le_H) h
  exact (characterOnCutout_injective χ).comp (placeAutToGlobalAt_injective v w h)

/-- The pointed local cyclic scalar evaluation in the arithmetic
Frobenius normalization. -/
def pointedCyclicScalarValue (a : Bˣ) : rationalModIntegers :=
  letI := Place.mapAlgebra (inc χ.le_H) h
  letI := Place.mapAlgebra_finite (inc χ.le_H) h
  letI := Place.mapAlgebra_isGalois h
  pointedCompletionInvariant ι χ.le_H (scalarCyclicClass B T (pointedCutoutCharacter χ ι) a)

theorem pointedCyclicScalarValue_zero_iff_norm (a : Bˣ) :
    pointedCyclicScalarValue χ ι a = 0 ↔ a ∈ (Place.normMap h).range := by
  letI := Place.mapAlgebra (inc χ.le_H) h
  letI := Place.mapAlgebra_finite (inc χ.le_H) h
  letI := Place.mapAlgebra_isGalois h
  let I := pointedCompletionInvariant ι χ.le_H
  let z := scalarCyclicClass B T (pointedCutoutCharacter χ ι) a
  have h0 : I z = 0 ↔ z = 0 := by
    constructor
    · intro he
      exact (pointedCompletionInvariant_injective ι χ.le_H) (he.trans (map_zero I).symm)
    · intro hz
      rw [hz,map_zero]
  exact h0.trans (scalarCyclicClass_zero_iff_norm B T (pointedCutoutCharacter χ ι)
    (pointedCutoutCharacter_injective χ ι) a)

/-- The canonical local Brauer invariant and its matched analytic
character have exactly the same zero locus, without a ramification
or residue-degree assumption. -/
theorem pointedCyclicScalarValue_zero_iff_matched (a : Bˣ) :
    pointedCyclicScalarValue χ ι a = 0 ↔ χ.hecke.component v a = 1 := by
  rw [pointedCyclicScalarValue_zero_iff_norm,← matched_component_kernel_eq_norm χ ι,
    Char.ker_toUnits,Char.mem_ker]

end Pointed

#print axioms pointedCyclicScalarValue_zero_iff_matched

end CasselsPointedCyclicBrauerKernelScratch
