module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalPrime

/-!
# The localization arrow of the two local factors

For an affine chart and a prime p, localizing the two factors and then
localizing at the diagonal prime recovers the ring of germs in the square.
The comparison below identifies both factor maps and the exact
multiplicative system of that last localization.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (p : PrimeSpectrum A)

local notation "Aₚ" => Localization.AtPrime p.asIdeal
local notation "E₀" => Envelope R A
local notation "Eₚ" => Envelope R Aₚ
local notation "D₀" => Localization.AtPrime (PrimeSpectrum.asIdeal (diagonalPrime R A p))
local notation "δ" => (Ideal.comap (multiplication R Aₚ) (IsLocalRing.maximalIdeal Aₚ))
local notation "Dₚ" => Localization.AtPrime δ

/-- The two ways of reaching the diagonal local ring are isomorphic
*over the original envelope*. -/
def chartTwiceLocalizationEquiv :
    letI : Algebra E₀ Eₚ := envelopeExtension R A Aₚ
    Dₚ ≃ₐ[E₀] D₀ := by
  letI : Algebra E₀ Eₚ := envelopeExtension R A Aₚ
  letI : IsLocalization.AtPrime Dₚ (diagonalPrime R A p).asIdeal :=
    chartDiagonalLocalRing_isLocalization R A p
  exact IsLocalization.algEquiv (diagonalPrime R A p).asIdeal.primeCompl Dₚ D₀

/-- The canonical on-chart arrow from the tensor of the two local rings
into the ring of the square at the diagonal prime. -/
def chartEnvelopeToLocalRing : Eₚ →+* D₀ :=
  (chartTwiceLocalizationEquiv R A p).toRingHom.comp (algebraMap Eₚ Dₚ)

/-- The native arrow is a localization at precisely the preimage of
the maximal ideal under diagonal multiplication. -/
theorem chartEnvelopeToLocalRing_isLocalization :
    letI : Algebra Eₚ D₀ := (chartEnvelopeToLocalRing R A p).toAlgebra
    IsLocalization.AtPrime D₀ δ := by
  let : Algebra E₀ Eₚ := envelopeExtension R A Aₚ
  let : Algebra Eₚ D₀ := (chartEnvelopeToLocalRing R A p).toAlgebra
  let e : Dₚ ≃ₐ[Eₚ] D₀ := AlgEquiv.ofRingEquiv
    (f := (chartTwiceLocalizationEquiv R A p).toRingEquiv) (fun _ => rfl)
  exact IsLocalization.isLocalization_of_algEquiv (Ideal.primeCompl δ) e

/-- The chart arrow restricts to ordinary localization on the original
tensor envelope. -/
theorem chartEnvelopeToLocalRing_comp :
    (chartEnvelopeToLocalRing R A p).comp (envelopeMap R A Aₚ).toRingHom =
      algebraMap E₀ D₀ := by
  let : Algebra E₀ Eₚ := envelopeExtension R A Aₚ
  apply RingHom.ext
  intro z
  exact (chartTwiceLocalizationEquiv R A p).commutes z

/-- Projection of the affine diagonal prime onto its first factor. -/
theorem diagonalPrime_comap_left :
    p = (diagonalPrime R A p).comap (includeLeftRingHom : A →+* E₀) := by
  ext a
  change a ∈ p.asIdeal ↔ Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] (1 : A)) ∈ p.asIdeal
  rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

/-- Projection of the affine diagonal prime onto its second factor. -/
theorem diagonalPrime_comap_right :
    p = (diagonalPrime R A p).comap (includeRight : A →ₐ[R] E₀).toRingHom := by
  ext a
  change a ∈ p.asIdeal ↔ Algebra.TensorProduct.lmul' R ((1 : A) ⊗ₜ[R] a) ∈ p.asIdeal
  rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul]

/-- On the first local-ring factor the chart arrow is the ordinary
localized left inclusion into the local ring of the square. -/
theorem chartEnvelopeToLocalRing_left :
    (chartEnvelopeToLocalRing R A p).comp (includeLeftRingHom : Aₚ →+* Eₚ) =
      Localization.localRingHom p.asIdeal (diagonalPrime R A p).asIdeal includeLeftRingHom
        (congrArg PrimeSpectrum.asIdeal (diagonalPrime_comap_left R A p)) := by
  apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  have h := RingHom.congr_fun (chartEnvelopeToLocalRing_comp R A p) (a ⊗ₜ[R] (1 : A))
  trans algebraMap E₀ D₀ (a ⊗ₜ[R] 1)
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, envelopeMap_tmul,
      map_one, includeLeftRingHom_apply, includeLeft_apply] using h
  · exact (Localization.localRingHom_to_map p.asIdeal (diagonalPrime R A p).asIdeal
      (includeLeftRingHom : A →+* E₀) _ a).symm

/-- On the second local-ring factor we similarly recover the localized
right inclusion, not an independent choice of a map. -/
theorem chartEnvelopeToLocalRing_right :
    (chartEnvelopeToLocalRing R A p).comp (includeRight : Aₚ →ₐ[R] Eₚ).toRingHom =
      Localization.localRingHom p.asIdeal (diagonalPrime R A p).asIdeal
        (includeRight : A →ₐ[R] E₀).toRingHom
        (congrArg PrimeSpectrum.asIdeal (diagonalPrime_comap_right R A p)) := by
  apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  have h := RingHom.congr_fun (chartEnvelopeToLocalRing_comp R A p) ((1 : A) ⊗ₜ[R] a)
  trans algebraMap E₀ D₀ (1 ⊗ₜ[R] a)
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, envelopeMap_tmul,
      map_one, includeRight_apply] using h
  · exact (Localization.localRingHom_to_map p.asIdeal (diagonalPrime R A p).asIdeal
      (includeRight : A →ₐ[R] E₀).toRingHom _ a).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
