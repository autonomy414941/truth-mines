module

public import TruthMines.Core.Geometry.Hodge.HKR.EnvelopeLocalization
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The tensor envelope and the actual diagonal stalk

On an affine chart, the prime on the geometric product lying on the
diagonal is the inverse image of the chart prime by multiplication, not
a product of two basic open neighbourhoods. Localizing the chart and
then localizing its envelope at the diagonal prime gives the original
diagonal local ring.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The affine geometric diagonal at a prime of the source. -/
def diagonalPrime (p : PrimeSpectrum A) : PrimeSpectrum (Envelope R A) :=
  PrimeSpectrum.comap (multiplication R A) p

/-- Under Mathlib's actual scheme fiber-square isomorphism, the affine
diagonal at a prime is exactly the tensor-envelope prime over multiplication. -/
theorem geometric_diagonal_prime (p : PrimeSpectrum A) :
    (AlgebraicGeometry.pullbackSpecIso R A A).hom
      (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R A))) p) =
        diagonalPrime R A p := by
  rw [AlgebraicGeometry.diagonal_SpecMap]
  change (((AlgebraicGeometry.pullbackSpecIso R A A).inv ≫
    (AlgebraicGeometry.pullbackSpecIso R A A).hom)
      ((Spec.map (CommRingCat.ofHom (multiplication R A))) p)) = _
  simp only [Iso.inv_hom_id]
  rfl

variable (p : PrimeSpectrum A)
local notation "Aₚ" => Localization.AtPrime p.asIdeal

/-- Contracting the diagonal prime after localizing a chart recovers the
diagonal prime before localization. -/
theorem diagonalPrime_localization_comap :
    ((IsLocalRing.maximalIdeal Aₚ).comap (multiplication R Aₚ)).comap
        (envelopeMap R A Aₚ).toRingHom = (diagonalPrime R A p).asIdeal := by
  ext z
  change multiplication R Aₚ (envelopeMap R A Aₚ z) ∈ IsLocalRing.maximalIdeal Aₚ ↔
    multiplication R A z ∈ p.asIdeal
  rw [show multiplication R Aₚ (envelopeMap R A Aₚ z) =
      algebraMap A Aₚ (multiplication R A z) from
    RingHom.congr_fun (multiplication_comp_envelopeMap R A Aₚ) z]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff Aₚ p.asIdeal _

/-- The doubly-localized tensor envelope is a model for the actual local
ring of the scheme fiber square at the diagonal point. -/
theorem chartDiagonalLocalRing_isLocalization :
    letI : Algebra (Envelope R A) (Envelope R Aₚ) := envelopeExtension R A Aₚ
    let q := (IsLocalRing.maximalIdeal Aₚ).comap (multiplication R Aₚ)
    letI : Algebra (Envelope R A) (Localization.AtPrime q) :=
      ((algebraMap _ (Localization.AtPrime q)).comp
        (envelopeMap R A Aₚ).toRingHom).toAlgebra
    IsLocalization.AtPrime (Localization.AtPrime q) (diagonalPrime R A p).asIdeal := by
  letI : Algebra (Envelope R A) (Envelope R Aₚ) := envelopeExtension R A Aₚ
  let q := (IsLocalRing.maximalIdeal Aₚ).comap (multiplication R Aₚ)
  let T := Localization.AtPrime q
  letI : Algebra (Envelope R A) T :=
    ((algebraMap (Envelope R Aₚ) T).comp (envelopeMap R A Aₚ).toRingHom).toAlgebra
  have : IsScalarTower (Envelope R A) (Envelope R Aₚ) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := envelope_isLocalization_submonoid R A Aₚ p.asIdeal.primeCompl
  rw [← diagonalPrime_localization_comap R A p]
  exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (p.asIdeal.primeCompl.map (envelopeDenominator R A)) T q

end TruthMines.Core.Geometry.Hodge.Hochschild
