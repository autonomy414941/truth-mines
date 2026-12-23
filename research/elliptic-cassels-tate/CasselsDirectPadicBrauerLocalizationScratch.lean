import CasselsBrauerLocalizationCompositeScratch
import CasselsRelativeBrauerSemilinearScratch
import CasselsNativeCyclicBaseChangeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsDirectPadicBrauerLocalizationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerSemilinearScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsBrauerLocalizationCompositeScratch CasselsRelativeBrauerDetectionScratch
open CasselsNativeCyclicBaseChangeScratch CasselsRelativeLocalCharacterScratch
open CategoryTheory Rep groupCohomology

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ L)
variable [(GKrel K L).Normal]

abbrev iAlg : Algebra (localField K ι) (localField L ι) :=
  (IntermediateField.inclusion (localField_monotone ι h)).toRingHom.toAlgebra

local notation "F" => localField K ι
local notation "E" => localField L ι
local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace L ι)

private abbrev cAlg := (Place.mapAlgebra (inc h) (completionsOver ι h)).toAlgebra

private abbrev autEquiv :
    letI := cAlg ι h
    letI := iAlg ι h
    Gal((Place.Completion w)/(Place.Completion v)) ≃* Gal(E/F) :=
  letI := cAlg ι h
  letI := iAlg ι h
  semilinearAutEquiv (completionEquiv K ι).toRingEquiv (completionEquiv L ι).toRingEquiv
    (completionEquiv_commutes ι h)

/-- The decomposition group of the pointed p-adic fields maps to
actual global automorphisms. The map is the original completion
decomposition map, up to the existing field isomorphism. -/
def modelDecomposition :
    letI := incAlg h
    letI := iAlg ι h
    Gal(E/F) →* Gal(L/K) :=
  letI := incAlg h
  letI := galoisRel h
  letI := cAlg ι h
  letI := iAlg ι h
  (placeAutToGlobalAt w v (completionsOver ι h)).comp (autEquiv ι h).symm.toMonoidHom

set_option maxHeartbeats 65000 in
/-- Pulling the local automorphism through the actual global
embedding commutes on elements, before taking cohomology. -/
theorem modelDecomposition_commutes :
    letI := incAlg h
    letI := iAlg ι h
    ∀ (s : Gal(E/F)) (x : L), toLocal L ι (modelDecomposition ι h s x) = s (toLocal L ι x) := by
  letI := incAlg h
  letI := galoisRel h
  letI := cAlg ι h
  letI := iAlg ι h
  change ∀ (s : Gal(E/F)) (x : L), _
  intro s x
  let g := (autEquiv ι h).symm s
  let e : (Place.Completion w) ≃+* E := (completionEquiv L ι).toRingEquiv
  let u (a : L) : Place.Completion w := algebraMap L (Place.Completion w) a
  let f := placeAutToGlobalAt w v (completionsOver ι h)
  calc
    _ = e (u (f g x)) := (completionEquiv_apply L ι _).symm
    _ = e (g (u x)) := congrArg e (localAutomorphismAt_commutes w v (completionsOver ι h) g x)
    _ = s (e (u x)) := e.apply_symm_apply _
    _ = _ := congrArg s (completionEquiv_apply L ι x)

def directPadicLocalization :
    letI := incAlg h
    letI := iAlg ι h
    relativeH2 K L ⟶ relativeH2 F E :=
  letI := incAlg h
  letI := iAlg ι h
  let f := modelDecomposition ι h
  groupCohomology.map f (coefficientUnitMap f (toLocal L ι) (modelDecomposition_commutes ι h)) 2

set_option maxHeartbeats 85000 in
/-- Direct localization on actual field units, then into the pointed
p-adic model, agrees with the intrinsic completed-field localization. -/
theorem directPadicLocalization_eq_completion :
    letI := incAlg h
    letI := galoisRel h
    letI := iAlg ι h
    directPadicLocalization ι h =
      relativeLocalizationAt w v (completionsOver ι h) ≫ (pointedRelativeH2Iso ι h).hom := by
  letI := incAlg h
  letI := galoisRel h
  letI := iAlg ι h
  change groupCohomology.map _ _ 2 = groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · rfl
  · apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    let a : Additive Lˣ := x
    let b : Additive (Place.Completion w)ˣ :=
      (completionUnitCoeffAt w v (completionsOver ι h)).hom a
    change toLocal L ι a.toMul.val = completionEquiv L ι b.toMul.val
    have hb : b.toMul.val = algebraMap L (Place.Completion w) a.toMul.val :=
      completionUnitCoeffAt_val w v (completionsOver ι h) a
    rw [hb]
    exact (completionEquiv_apply L ι a.toMul.val).symm

#print axioms modelDecomposition_commutes
#print axioms directPadicLocalization_eq_completion

end CasselsDirectPadicBrauerLocalizationScratch
