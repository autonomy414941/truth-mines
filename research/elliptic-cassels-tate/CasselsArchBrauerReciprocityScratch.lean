import CasselsPointedCyclicBrauerKernelScratch
import CasselsRationalHeckeReciprocityScratch
import CasselsArchBrauerCanonicalEvaluationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsArchBrauerReciprocityScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Place.Infinity TruthMines.Core.NumberTheory.Transcendence
open CasselsArchBrauerCanonicalEvaluationScratch CasselsArchRelativeBrauerInvariantScratch
open CasselsRelativeLocalCharacterScratch CasselsCanonicalBrauerKernelScratch
open CasselsFiniteTateCharacterScratch CasselsRationalHeckeReciprocityScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsPointedCyclicBrauerKernelScratch
open CasselsRationalCircleTorsionScratch
open scoped Classical

section Local

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)

local notation "F" => Place.Completion (Place.inf v)
local notation "E" => Place.Completion (Place.inf w)

private abbrev half := Multiplicative.ofAdd (rationalClass (1/2 : ℚ))

private theorem archValue_range (a : Fˣ) :
    archValueOnScalar v w a = 1 ∨ archValueOnScalar v w a = half := by
  by_cases hW : w.IsComplex
  · by_cases hs : sign v a = 1 <;> simp [archValueOnScalar, hW, signToHalf, hs]
  · simp [archValueOnScalar,hW]

/-- The faithful Bockstein class has the genuine normalized sign
value at the actual archimedean completion. -/
theorem archRelativeInvariant_on_cyclicScalar :
    letI aFE := Place.mapAlgebra (algebraMap K L) h
    letI fFE := Place.mapAlgebra_finite (algebraMap K L) h
    letI gFE := Place.mapAlgebra_isGalois h
    ∀ (ψ : Gal(E/F) →* qbarˣ), Function.Injective ψ → ∀ a : Fˣ,
      archRelativeInvariant h (Multiplicative.ofAdd (scalarCyclicClass F E ψ a)) =
        archValueOnScalar v w a := by
  let aFE := Place.mapAlgebra (algebraMap K L) h
  let fFE := Place.mapAlgebra_finite (algebraMap K L) h
  let gFE := Place.mapAlgebra_isGalois h
  let gC := archCompletion_isCyclic h
  intro ψ hψ a
  let I := archRelativeInvariant h
  let x := Multiplicative.ofAdd (scalarCyclicClass F E ψ a)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(E/F))
  have hI (c : Multiplicative (relativeH2 F E)) : I c = 1 ↔ c = 1 := by
    rw [← map_one I]
    exact (archRelativeInvariant_injective h).eq_iff
  have hx : I x = 1 ↔ a ∈ (Place.normMap h).range := by
    rw [hI]
    change scalarCyclicClass F E ψ a = 0 ↔ _
    exact scalarCyclicClass_zero_iff_norm F E ψ hψ a
  have hN : relativeClassMul F E g hg a = 1 ↔ a ∈ (Place.normMap h).range := by
    change a ∈ (relativeClassMul F E g hg).ker ↔ _
    rw [relativeClassMul_ker]
    rfl
  have ha : archValueOnScalar v w a = 1 ↔ a ∈ (Place.normMap h).range := by
    rw [← archRelativeInvariant_on_scalar h a g hg,hI,hN]
  obtain ⟨c,hc⟩ := relativeClassMul_surjective F E g hg x
  have hRange : I x = 1 ∨ I x = half := by
    rw [← hc,archRelativeInvariant_on_scalar h c g hg]
    exact archValue_range c
  by_cases hn : a ∈ (Place.normMap h).range
  · exact (hx.2 hn).trans (ha.2 hn).symm
  · exact (hRange.resolve_left (hx.not.2 hn)).trans
      ((archValue_range a).resolve_left (ha.not.2 hn)).symm

end Local

section Matched

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace χ.H}
variable (h : (Place.inf w).comap (algebraMap K χ.H) = Place.inf v)

local notation "F" => Place.Completion (Place.inf v)
local notation "E" => Place.Completion (Place.inf w)

def archCutoutCharacter :
    letI := Place.mapAlgebra (algebraMap K χ.H) h
    Gal(E/F) →* qbarˣ :=
  letI := Place.mapAlgebra (algebraMap K χ.H) h
  (characterOnCutout χ).comp (placeAutToGlobalAt (Place.inf w) (Place.inf v) h)

/-- At infinity the actual normalized Brauer value is the
matched Hecke value for the same finite cyclic cutout. -/
theorem arch_cyclicBrauer_matched_value (a : Fˣ) :
    letI := Place.mapAlgebra (algebraMap K χ.H) h
    letI := Place.mapAlgebra_finite (algebraMap K χ.H) h
    letI := Place.mapAlgebra_isGalois h
    (archRelativeInvariant h (Multiplicative.ofAdd (scalarCyclicClass F E (archCutoutCharacter χ h) a))).toAdd =
      (rationalComponent χ.hecke (Place.inf v) a).toAdd := by
  let aFE := Place.mapAlgebra (algebraMap K χ.H) h
  let fFE := Place.mapAlgebra_finite (algebraMap K χ.H) h
  let gFE := Place.mapAlgebra_isGalois h
  have hχ : Function.Injective (archCutoutCharacter χ h) :=
    (characterOnCutout_injective χ).comp (placeAutToGlobalAt_injective (Place.inf v) (Place.inf w) h)
  exact (congrArg Multiplicative.toAdd (archRelativeInvariant_on_cyclicScalar h _ hχ a)).trans
    (rationalComponent_arch χ h a).symm

end Matched

#print axioms arch_cyclicBrauer_matched_value

end CasselsArchBrauerReciprocityScratch
