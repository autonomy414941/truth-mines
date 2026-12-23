import CasselsPointedFiniteBrauerInvariantScratch
import CasselsCyclicFieldBrauerNormScratch
import CasselsFiniteCharacterBrauerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCanonicalBrauerKernelScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CategoryTheory Rep groupCohomology
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsPAdicAbsoluteUnramifiedCoverScratch
open CasselsPAdicAbsoluteInvariantGlueScratch CasselsFiniteNativeGlueScratch CasselsUnramifiedResidueLiftsScratch
open CasselsCanonicalPadicBrauerInvariantScratch CasselsRationalCircleTorsionScratch
open CasselsPadicRelativeModelInvariantScratch CasselsRelativeBrauerSemilinearScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsRelativeLocalCharacterScratch
open CasselsFiniteTateCharacterScratch CasselsFiniteCharacterBrauerScratch CasselsBrauerBocksteinScratch
open CasselsCyclicFieldBrauerNormScratch CasselsUnramifiedFrobeniusGeneratorScratch

section Canonical

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F] [CharZero F]
variable [Finite (res F)]

/-- Identify the canonical arithmetic-positive invariant with the
actual isomorphism already obtained in unramified charts. -/
theorem canonicalPadicBrauerInvariant_bijective :
    Function.Bijective (canonicalPadicBrauerInvariant p F) := by
  letI : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let e := pAdicClosureModelComparison p F
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integers F)
  obtain ⟨g,hg₀,hg⟩ := exists_geoFrob_mem_fixingSubgroup F
  let s : F.fixingSubgroup := ⟨g,hg₀⟩
  let I := absoluteUnramifiedInvariant p F e π hπ s
  have he : canonicalPadicBrauerInvariant p F = I := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,hn,a,ha⟩ := absoluteH2_unramified_cover p F e x
    let i : ℕ+ := ⟨n,Nat.pos_of_ne_zero hn.out⟩
    let a' : unramifiedChartSource p F i := a
    have h : unramifiedIntoAbsolute p F e i a' = x := ha
    rw [← h,canonicalPadicBrauerInvariant_onStage p F π hπ s hg]
    exact (absoluteUnramifiedInvariant_onStage p F e π hπ s i a').symm
  rw [he]
  exact (absoluteUnramifiedInvariantEquiv p F e π hπ s hg).bijective

end Canonical

section Pointed

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ C)
variable [(GKrel K C).Normal]

theorem pointedCompletionInvariant_injective :
    Function.Injective (pointedCompletionInvariant ι h) := by
  letI := Place.mapAlgebra (inc h) (completionsOver ι h)
  letI := inclusionAlgebra (localField_monotone ι h)
  let F := localField K ι
  let E := localField C ι
  letI : CharZero F := Local.charZero p F
  letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  letI : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let hFE := localField_monotone ι h
  let gE := pointed_isGalois ι h
  have hM : Function.Injective (finiteModelInvariant p F E hFE gE) :=
    (canonicalPadicBrauerInvariant_bijective p F).1.comp (finiteModelInflation_injective p F E hFE gE)
  exact hM.comp (pointedRelativeH2Iso ι h).toLinearEquiv.injective

end Pointed

section Cyclic

variable (B T : Type) [Field B] [Field T] [Algebra B T] [FiniteDimensional B T] [IsGalois B T]
variable (χ : Gal(T/B) →* qbarˣ)

local instance : NeZero (Nat.card Gal(T/B)) := ⟨Nat.card_pos.ne'⟩

private def actualScalar (a : Bˣ) : Rep.ofAlgebraAutOnUnits B T :=
  Additive.ofMul (Units.map (algebraMap B T).toMonoidHom a)

private theorem actualScalar_fixed (a : Bˣ) (s : Gal(T/B)) :
    (Rep.ofAlgebraAutOnUnits B T).ρ s (actualScalar B T a) = actualScalar B T a :=
  congrArg Additive.ofMul (Units.ext (s.commutes a.val))

/-- The true normalized cyclic class of a scalar, on ordinary
relative field-unit cohomology. -/
def scalarCyclicClass (a : Bˣ) : relativeH2 B T :=
  (characterBrauer Gal(T/B) (Rep.ofAlgebraAutOnUnits B T)
    (actualScalar B T a) (actualScalar_fixed B T a) (finiteRationalCharacter χ)).toAdd

theorem scalarCyclicClass_zero_iff_norm (hχ : Function.Injective χ) (a : Bˣ) :
    scalarCyclicClass B T χ a = 0 ↔ a ∈ (Units.map (Algebra.norm B (S := T))).range := by
  let q := rootExponent (Nat.card Gal(T/B)) χ (finite_root_pow χ)
  have hq : Function.Bijective q := rootExponent_of_finite_order χ (finite_root_pow χ) hχ
  obtain ⟨s,hs⟩ := hq.2 (Multiplicative.ofAdd 1)
  exact characterBrauer_zero_iff_field_norm B T s q hs (pow_card_eq_one' (x := s)) hq.1 a

end Cyclic

#print axioms pointedCompletionInvariant_injective
#print axioms scalarCyclicClass_zero_iff_norm

end CasselsCanonicalBrauerKernelScratch
