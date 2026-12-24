module

public import TruthMines.Core.Geometry.Hodge.HKR.EnvelopeLocalization
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The tensor envelope and the actual diagonal stalk

On an affine chart, the point of the geometric product lying on the
diagonal is the inverse image of the chart prime by multiplication, not
a product of two basic open neighbourhoods. Localizing the chart and
then localizing its envelope at the diagonal prime yields a localization model of the original
diagonal local ring.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

/-- The doubly-localized tensor envelope has the universal property of the local
ring of the tensor envelope at the affine diagonal prime. -/
theorem chartDiagonalLocalRing_isLocalization :
    letI : Algebra (Envelope R A) (Envelope R Aₚ) := envelopeExtension R A Aₚ
    let q := (IsLocalRing.maximalIdeal Aₚ).comap (multiplication R Aₚ)
    IsLocalization.AtPrime (Localization.AtPrime q) (diagonalPrime R A p).asIdeal := by
  let : Algebra (Envelope R A) (Envelope R Aₚ) := envelopeExtension R A Aₚ
  let q := (IsLocalRing.maximalIdeal Aₚ).comap (multiplication R Aₚ)
  let T := Localization.AtPrime q
  have := envelope_isLocalization_submonoid R A Aₚ p.asIdeal.primeCompl
  have he : (q.comap (algebraMap (Envelope R A) (Envelope R Aₚ))).primeCompl =
      (diagonalPrime R A p).asIdeal.primeCompl := by
    ext z
    change z ∉ q.comap (envelopeMap R A Aₚ).toRingHom ↔ z ∉ (diagonalPrime R A p).asIdeal
    rw [diagonalPrime_localization_comap R A p]
  change IsLocalization (diagonalPrime R A p).asIdeal.primeCompl T
  rw [← he]
  exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (p.asIdeal.primeCompl.map (envelopeDenominator R A)) T q

section OpenChart

variable {X S : Scheme.{u}} (f : X ⟶ S) (e : Spec (.of R) ≅ S)
  (j : Spec (.of A) ⟶ X)
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)

/-- The open chart of the geometric fiber square associated to an affine chart
of the source. Its whole spectrum is used; no rectangular basis for the square is assumed. -/
def diagonalSquareChart : Spec (.of (Envelope R A)) ⟶ pullback f f :=
  (AlgebraicGeometry.pullbackSpecIso R A A).inv ≫
    pullback.map _ _ f f j j e.hom hj.symm hj.symm

instance [IsOpenImmersion j] : IsOpenImmersion (diagonalSquareChart R A f e j hj) := by
  unfold diagonalSquareChart
  infer_instance

/-- In the chosen chart, the first scheme projection comes from the first
factor of the tensor product, including its actual structure-sheaf map. -/
@[reassoc] theorem diagonalSquareChart_fst :
    diagonalSquareChart R A f e j hj ≫ pullback.fst f f =
      Spec.map (CommRingCat.ofHom (S := Envelope R A)
        Algebra.TensorProduct.includeLeftRingHom) ≫ j := by
  simp [diagonalSquareChart]

/-- The second projection is induced by the other tensor inclusion. -/
@[reassoc] theorem diagonalSquareChart_snd :
    diagonalSquareChart R A f e j hj ≫ pullback.snd f f =
      Spec.map (CommRingCat.ofHom (R := A) (S := Envelope R A)
        Algebra.TensorProduct.includeRight.toRingHom) ≫ j := by
  simp [diagonalSquareChart]

/-- The affine diagonal followed by the square chart agrees, as a scheme
morphism, with the restriction of the global diagonal. -/
theorem diagonalSquareChart_comm :
    Spec.map (CommRingCat.ofHom (multiplication R A)) ≫ diagonalSquareChart R A f e j hj =
      j ≫ pullback.diagonal f := by
  have h : pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫
      pullback.map _ _ f f j j e.hom hj.symm hj.symm =
        j ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp
  rw [AlgebraicGeometry.diagonal_SpecMap, Category.assoc] at h
  exact h

/-- Equality of the points in the actual geometric square, not just contracted ideals. -/
theorem diagonalSquareChart_point (p : PrimeSpectrum A) :
    diagonalSquareChart R A f e j hj (diagonalPrime R A p) =
      pullback.diagonal f (j p) := by
  exact congrArg (fun (g : Spec (.of A) ⟶ pullback f f) => g p)
    (diagonalSquareChart_comm R A f e j hj)

local instance openChart_stalkMap_isIso {U V : Scheme.{u}}
    (g : U ⟶ V) [hg : IsOpenImmersion g] (z : U) : IsIso (g.stalkMap z) :=
  (IsOpenImmersion.iff_isIso_stalkMap.mp hg).2 z

/-- The structure stalk on the global fiber square at a diagonal point is
the localization of the tensor envelope of any affine chart there. -/
def geometricDiagonalStalkIso [IsOpenImmersion j] (p : PrimeSpectrum A) :
    (pullback f f).presheaf.stalk (pullback.diagonal f (j p)) ≅
      CommRingCat.of (Localization.AtPrime (diagonalPrime R A p).asIdeal) :=
  (pullback f f).presheaf.stalkCongr (.of_eq (diagonalSquareChart_point R A f e j hj p).symm) ≪≫
    asIso ((diagonalSquareChart R A f e j hj).stalkMap (diagonalPrime R A p)) ≪≫
    Spec.stalkIso (.of (Envelope R A)) (diagonalPrime R A p)

/-- Restricting a scheme morphism to two compatible open charts
identifies its stalk arrow with the original one. -/
private def chartStalkArrowIso {U V X Y : Scheme.{u}} (g : X ⟶ Y) (b : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ g = b ≫ j) (x : U) :
    Arrow.mk (g.stalkMap (i x)) ≅ Arrow.mk (b.stalkMap x) := by
  have hp : g (i x) = j (b x) := congrArg (fun (k : U ⟶ Y) => k x) h
  refine Arrow.isoMk
    (Y.presheaf.stalkCongr (.of_eq hp) ≪≫ asIso (j.stalkMap (b x))) (asIso (i.stalkMap x)) ?_
  have e := Scheme.Hom.stalkMap_congr_hom _ _ h x
  simpa only [Scheme.Hom.stalkMap_comp, Arrow.mk_hom, Iso.trans_hom, asIso_hom,
    Category.assoc] using e.symm

/-- The scheme-theoretic diagonal map on stalks on an arbitrary scheme,
expressed as a morphism of rings, is the localization of affine
multiplication. In particular both endpoints and the map between them
are identified, not just the isomorphism types of the rings. -/
@[no_expose]
def geometricDiagonalStalkArrowIso [IsOpenImmersion j] (p : PrimeSpectrum A) :
    Arrow.mk ((pullback.diagonal f).stalkMap (j p)) ≅
      Arrow.mk (CommRingCat.ofHom (Localization.localRingHom
        (diagonalPrime R A p).asIdeal p.asIdeal (multiplication R A) rfl)) :=
  chartStalkArrowIso (pullback.diagonal f) (Spec.map (CommRingCat.ofHom (multiplication R A)))
    j (diagonalSquareChart R A f e j hj) (diagonalSquareChart_comm R A f e j hj).symm p ≪≫
    Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (multiplication R A)) p

end OpenChart

end TruthMines.Core.Geometry.Hodge.Hochschild
