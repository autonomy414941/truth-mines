import CasselsPAdicBarTransitionScratch
import CasselsGlueRelativeInvariantScratch
import Mathlib.Data.PNat.Basic

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedStageDegreesScratch CasselsUnramifiedStageTransitionScratch
open CasselsRelativeLocalCharacterScratch CasselsRationalCircleTorsionScratch
open CasselsPAdicBarInvariantValueScratch CasselsPAdicBarTransitionScratch
open CasselsPAdicAbsoluteUnramifiedCoverScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsGlueRelativeInvariantScratch CasselsFiniteNativeGlueScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicAbsoluteInvariantGlueScratch

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F] [CharZero F]
variable (e : Qpbar p ≃ₐ[F] AlgebraicClosure F)
variable (π : integers F) (hπ : Irreducible π) (s : F.fixingSubgroup)

private instance positiveDegree_neZero (n : ℕ+) : NeZero (n : ℕ) := ⟨n.prop.ne'⟩

abbrev unramifiedResidue (n : ℕ+) := residueStageFor p F (n : ℕ)

abbrev unramifiedChartSource (n : ℕ+) :=
  relativeH2 F (unramifiedModelStage p F (unramifiedResidue p F n))

abbrev unramifiedIntoAbsolute (n : ℕ+) :
    unramifiedChartSource p F n →+ continuousCohomology 2 (AbsoluteUnitTop F) :=
  (modelStageInflation e (unramifiedModelStage p F (unramifiedResidue p F n))).toAddMonoidHom

abbrev unramifiedChart (n : ℕ+) : unramifiedChartSource p F n →+ rationalModIntegers :=
  liftBarInvariant p F (unramifiedResidue p F n) π hπ s

private def stageTransitionAdd {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {E W : FiniteGaloisIntermediateField K Ω} (h : E.toIntermediateField ≤ W.toIntermediateField) :
    relativeH2 K E →+ relativeH2 K W :=
  (modelStageTransition h).hom.toAddMonoidHom

private def unramifiedChartTransition (n m : ℕ+)
    (h : unramifiedResidue p F n ≤ unramifiedResidue p F m) :
    unramifiedChartSource p F n →+ unramifiedChartSource p F m :=
  stageTransitionAdd (E := unramifiedModelStage p F (unramifiedResidue p F n))
    (W := unramifiedModelStage p F (unramifiedResidue p F m)) (relativeLift_mono p F h)

private theorem unramifiedIntoAbsolute_transition (n m : ℕ+)
    (h : unramifiedResidue p F n ≤ unramifiedResidue p F m) :
    (unramifiedIntoAbsolute p F e m).comp (unramifiedChartTransition p F n m h) =
      unramifiedIntoAbsolute p F e n :=
  AddMonoidHom.ext (fun a => modelStageInflation_natural e (relativeLift_mono p F h) a)

omit [CharZero F] in
private theorem unramifiedChart_transition (n m : ℕ+)
    (h : unramifiedResidue p F n ≤ unramifiedResidue p F m) :
    (unramifiedChart p F π hπ s m).comp (unramifiedChartTransition p F n m h) =
      unramifiedChart p F π hπ s n :=
  AddMonoidHom.ext (fun a => liftBarInvariant_transition p F h π hπ s a)

theorem exists_unique_absolute_unramifiedInvariant :
    ∃! f : continuousCohomology 2 (AbsoluteUnitTop F) →+ rationalModIntegers,
      ∀ n a, f (unramifiedIntoAbsolute p F e n a) = unramifiedChart p F π hπ s n a := by
  refine exists_unique_glued_invariant (unramifiedIntoAbsolute p F e) (unramifiedChart p F π hπ s) ?_ ?_ ?_
  · intro n
    exact modelStageInflation_injective e _
  · intro x
    obtain ⟨n,hn,a,ha⟩ := absoluteH2_unramified_cover p F e x
    exact ⟨⟨n,Nat.pos_of_ne_zero hn.out⟩,a,ha⟩
  · intro n m
    let k : ℕ+ := ⟨(n : ℕ)*(m : ℕ),Nat.mul_pos n.prop m.prop⟩
    have hn : unramifiedResidue p F n ≤ unramifiedResidue p F k :=
      residueStageFor_mono_divides p F (dvd_mul_right _ _)
    have hm : unramifiedResidue p F m ≤ unramifiedResidue p F k :=
      residueStageFor_mono_divides p F (dvd_mul_left _ _)
    exact ⟨k,unramifiedChartTransition p F n k hn,unramifiedChartTransition p F m k hm,
      unramifiedIntoAbsolute_transition p F e n k hn,unramifiedIntoAbsolute_transition p F e m k hm,
      unramifiedChart_transition p F π hπ s n k hn,unramifiedChart_transition p F π hπ s m k hm⟩

/-- The glued invariant on the actual absolute field-unit H². -/
def absoluteUnramifiedInvariant : continuousCohomology 2 (AbsoluteUnitTop F) →+ rationalModIntegers :=
  (exists_unique_absolute_unramifiedInvariant p F e π hπ s).exists.choose

theorem absoluteUnramifiedInvariant_onStage (n : ℕ+) (a : unramifiedChartSource p F n) :
    absoluteUnramifiedInvariant p F e π hπ s (unramifiedIntoAbsolute p F e n a) =
      unramifiedChart p F π hπ s n a :=
  (exists_unique_absolute_unramifiedInvariant p F e π hπ s).exists.choose_spec n a

variable [Finite (res F)] (hs : IsGeoFrob s.val (localResCard F))

include hs in
theorem absoluteUnramifiedInvariant_injective :
    Function.Injective (absoluteUnramifiedInvariant p F e π hπ s) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).1
  apply eq_bot_iff.2
  intro x hx
  obtain ⟨n,hn,a,ha⟩ := absoluteH2_unramified_cover p F e x
  let i : ℕ+ := ⟨n,Nat.pos_of_ne_zero hn.out⟩
  change unramifiedIntoAbsolute p F e i a = x at ha
  have hc : unramifiedChart p F π hπ s i a = 0 := by
    rw [← absoluteUnramifiedInvariant_onStage p F e π hπ s i a,ha]
    exact hx
  have hzero := (liftBarInvariant_injective p F (unramifiedResidue p F i) π hπ s hs)
    (hc.trans (map_zero _).symm)
  exact AddSubgroup.mem_bot.2 (ha.symm.trans (hzero ▸ map_zero _))

include hs in
theorem absoluteUnramifiedInvariant_surjective :
    Function.Surjective (absoluteUnramifiedInvariant p F e π hπ s) := by
  intro y
  obtain ⟨n,hn,a,ha⟩ := rationalModIntegers_exists_finite y
  let i : ℕ+ := ⟨n,Nat.pos_of_ne_zero hn.out⟩
  let R := unramifiedResidue p F i
  let c : unramifiedChartSource p F i := liftUniformizerCarryClass p F R π hπ s hs
  have hDegree : liftDegree p F R = n :=
    lift_degree_from_residue_rank p F R n (residueStageFor_finrank p F n)
  refine ⟨unramifiedIntoAbsolute p F e i (a • c),?_⟩
  calc
    _ = unramifiedChart p F π hπ s i (a • c) :=
      absoluteUnramifiedInvariant_onStage p F e π hπ s i (a • c)
    _ = a • liftBarInvariant p F R π hπ s c :=
      (unramifiedChart p F π hπ s i).map_zsmul a c
    _ = a • rationalClass ((1 : ℚ) / (liftDegree p F R : ℚ)) :=
      congrArg (a • ·) (liftBarInvariant_positive_normalization p F R π hπ s hs)
    _ = _ := by
      rw [hDegree,← map_zsmul]
      rw [finiteInvariantIntoRationalModIntegers_intCast] at ha
      simpa [zsmul_eq_mul,div_eq_mul_inv] using ha

/-- The absolute local invariant is an isomorphism, on the genuine
group and with the arithmetic Frobenius normalization. -/
def absoluteUnramifiedInvariantEquiv :
    continuousCohomology 2 (AbsoluteUnitTop F) ≃+ rationalModIntegers :=
  AddEquiv.ofBijective (absoluteUnramifiedInvariant p F e π hπ s)
    ⟨absoluteUnramifiedInvariant_injective p F e π hπ s hs,
      absoluteUnramifiedInvariant_surjective p F e π hπ s hs⟩

#print axioms absoluteUnramifiedInvariantEquiv

end CasselsPAdicAbsoluteInvariantGlueScratch
