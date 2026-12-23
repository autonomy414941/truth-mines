import CasselsPAdicAbsoluteBrauerExistenceScratch
import CasselsPAdicInvariantChoicesScratch
import CasselsBarCharacterInvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCanonicalPadicBrauerInvariantScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CategoryTheory Rep groupCohomology
open CasselsUnramifiedResidueLiftsScratch CasselsFiniteNativeGlueScratch
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsPAdicAbsoluteInvariantGlueScratch
open CasselsPAdicAbsoluteUnramifiedCoverScratch CasselsRationalCircleTorsionScratch
open CasselsPAdicInvariantChoicesScratch CasselsPAdicBarInvariantValueScratch
open CasselsPAdicLiftBarOrderScratch CasselsUnramifiedFrobeniusGeneratorScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsBarH2InvariantScratch
open CasselsBarCharacterInvariantScratch CasselsBrauerBocksteinScratch
open CasselsRelativeLocalCharacterScratch

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F] [CharZero F]
variable [Finite (res F)]

/-- The finite unramified charts cover ordinary absolute classes, so
their independence of auxiliary uniformizer and lift is global. -/
theorem absoluteInvariant_choices (e : Qpbar p ≃ₐ[F] AlgebraicClosure F)
    (π τ : integers F) (hπ : Irreducible π) (hτ : Irreducible τ)
    (s t : F.fixingSubgroup) (hs : IsGeoFrob s.val (localResCard F))
    (ht : IsGeoFrob t.val (localResCard F)) :
    absoluteUnramifiedInvariant p F e π hπ s = absoluteUnramifiedInvariant p F e τ hτ t := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n,hn,a,ha⟩ := absoluteH2_unramified_cover p F e x
  let i : ℕ+ := ⟨n,Nat.pos_of_ne_zero hn.out⟩
  let a' : unramifiedChartSource p F i := a
  have h : unramifiedIntoAbsolute p F e i a' = x := ha
  calc
    _ = unramifiedChart p F π hπ s i a' :=
      (congrArg (absoluteUnramifiedInvariant p F e π hπ s) h.symm).trans
        (absoluteUnramifiedInvariant_onStage p F e π hπ s i a')
    _ = unramifiedChart p F τ hτ t i a' :=
      congrArg (fun u => u a')
        (liftBarInvariant_independent p F (unramifiedResidue p F i) π τ hπ hτ s t hs ht)
    _ = _ := (absoluteUnramifiedInvariant_onStage p F e τ hτ t i a').symm.trans
      (congrArg (absoluteUnramifiedInvariant p F e τ hτ t) h)

private structure Normalization where
  uniformizer : integers F
  irreducible : Irreducible uniformizer
  frobenius : F.fixingSubgroup
  frobenius_spec : IsGeoFrob frobenius.val (localResCard F)

private def selections : Normalization p F := by
  letI : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  obtain ⟨g,hg,hgeo⟩ := Classical.indefiniteDescription _ (exists_geoFrob_mem_fixingSubgroup F)
  let π := Classical.indefiniteDescription _ (IsDiscreteValuationRing.exists_irreducible (integers F))
  exact ⟨π.val,π.prop,⟨g,hg⟩,hgeo⟩

/-- Canonical arithmetic-positive invariant on the ordinary absolute
Brauer type of an actual p-adic intermediate field. -/
def canonicalPadicBrauerInvariant :
    continuousCohomology 2 (AbsoluteUnitTop F) →+ rationalModIntegers :=
  let A := selections p F
  absoluteUnramifiedInvariant p F (pAdicClosureModelComparison p F)
    A.uniformizer A.irreducible A.frobenius

/-- Every indicated unramified chart computes the same invariant. -/
theorem canonicalPadicBrauerInvariant_onStage
    (π : integers F) (hπ : Irreducible π) (s : F.fixingSubgroup)
    (hs : IsGeoFrob s.val (localResCard F)) (n : ℕ+) (x : unramifiedChartSource p F n) :
    canonicalPadicBrauerInvariant p F (unramifiedIntoAbsolute p F (pAdicClosureModelComparison p F) n x) =
      unramifiedChart p F π hπ s n x := by
  let A := selections p F
  unfold canonicalPadicBrauerInvariant
  rw [absoluteInvariant_choices p F _ A.uniformizer π A.irreducible hπ A.frobenius s A.frobenius_spec hs,
    absoluteUnramifiedInvariant_onStage]

/-- The genuine character class over a canonical unramified chart
has positive Frobenius evaluation on the actual base uniformizer. -/
theorem canonicalPadicBrauerInvariant_of_uniformizer_character
    (π : integers F) (hπ : Irreducible π) (s : F.fixingSubgroup)
    (hs : IsGeoFrob s.val (localResCard F)) (n : ℕ+)
    (χ : Gal(relativeResidueLiftStage p F (unramifiedResidue p F n)/F) →*
      Multiplicative rationalModIntegers) :
    let R := unramifiedResidue p F n
    let x := (characterBrauer _ (liftUnitRep p F R) (liftedBaseUniformizerUnit p F R π hπ)
      (liftedBaseUniformizerUnit_fixed p F R π hπ) χ).toAdd
    canonicalPadicBrauerInvariant p F
      (unramifiedIntoAbsolute p F (pAdicClosureModelComparison p F) n x) =
      (χ (arithmeticLiftGenerator p F R s)).toAdd := by
  let R := unramifiedResidue p F n
  letI : NeZero (liftDegree p F R) := ⟨(liftDegree_pos p F R).ne'⟩
  let x : unramifiedChartSource p F n :=
    (characterBrauer _ (liftUnitRep p F R) (liftedBaseUniformizerUnit p F R π hπ)
      (liftedBaseUniformizerUnit_fixed p F R π hπ) χ).toAdd
  change canonicalPadicBrauerInvariant p F
      (unramifiedIntoAbsolute p F (pAdicClosureModelComparison p F) n x) =
      (χ (arithmeticLiftGenerator p F R s)).toAdd
  refine (canonicalPadicBrauerInvariant_onStage p F π hπ s hs n x).trans ?_
  have h := barH2Invariant_of_character (liftUnitRep p F R) (arithmeticLiftGenerator p F R s)
    (liftDegree p F R) (liftArithmeticGenerator_pow p F R s)
    (liftBarOrder p F R π hπ) (liftBarOrder_invariant p F R π hπ)
    (liftedBaseUniformizerUnit p F R π hπ) (liftedBaseUniformizerUnit_fixed p F R π hπ) χ
  change unramifiedChart p F π hπ s n x =
    (χ (arithmeticLiftGenerator p F R s)).toAdd
  have h' : unramifiedChart p F π hπ s n x =
      liftBarOrder p F R π hπ (liftedBaseUniformizerUnit p F R π hπ) •
        (χ (arithmeticLiftGenerator p F R s)).toAdd := h
  refine h'.trans ?_
  have hU : liftBarOrder p F R π hπ (liftedBaseUniformizerUnit p F R π hπ) = 1 :=
    liftBarOrder_uniformizer_value p F R π hπ
  exact (congrArg (fun m : ℤ => m • (χ (arithmeticLiftGenerator p F R s)).toAdd) hU).trans
    (one_zsmul _)

#print axioms absoluteInvariant_choices
#print axioms canonicalPadicBrauerInvariant_of_uniformizer_character

end CasselsCanonicalPadicBrauerInvariantScratch
