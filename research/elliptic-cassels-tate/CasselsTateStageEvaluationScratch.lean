import CasselsTateStageEvalCoreScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateStageRepresentationScratch.PointStage

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateActualValueScratch CasselsTateFurtherEvaluationScratch
open CasselsTateNativeCompletionTowerScratch CasselsTateStageGaugeSumScratch
open CasselsTateCoherentArchLiftScratch CasselsTateNativeResidualFamilyScratch
open CasselsTateSameStagePairingScratch CasselsTateSameStageRightScratch CasselsTateDiagonalLineScratch
open CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] qbAlg

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (C T : PointStage K) (W : WeierstrassCurve K) [W.IsElliptic]

/-- The exact transport law needed by the finite normal-stage
construction. This predicate concerns the actual pointed local sums. -/
def InflationStable : Prop :=
  ∀ (C T : PointStage K) (h : C.field ≤ T.field) (v : rationalModIntegers)
    (a b : C.Cocycles W), C.Value W v a b →
    T.Value W v (C.enlarge T h W a) (C.enlarge T h W b)

theorem value_enlarge (stable : InflationStable W) (h : C.field ≤ T.field)
    (v : rationalModIntegers) (a b : C.Cocycles W) (e : C.Value W v a b) :
    T.Value W v (C.enlarge T h W a) (C.enlarge T h W b) :=
  stable C T h v a b e

/-- All the indicated true cochain evaluations may be computed
at one common finite Galois extension, without altering known values. -/
theorem exists_values_enlarge (stable : InflationStable W) (pairs : List (C.Cocycles W × C.Cocycles W))
    (loc : ∀ P ∈ pairs, C.HasPoints W P.1 ∧ C.HasPoints W P.2) :
    ∃ D : PointStage K, ∃ h : C.field ≤ D.field,
      ∀ P ∈ pairs, ∃ v, D.Value W v (C.enlarge D h W P.1) (C.enlarge D h W P.2) := by
  induction pairs with
  | nil =>
    refine ⟨C,le_rfl,fun _ hp => ?_⟩
    simp at hp
  | cons a tail ih =>
    obtain ⟨D,h,ev⟩ := ih (fun P hp => loc P (List.mem_cons_of_mem a hp))
    have hP := loc a (by simp)
    obtain ⟨U,k,v,hv⟩ := D.exists_value_enlarge W (C.enlarge D h W a.1) (C.enlarge D h W a.2)
      (C.hasPoints_enlarge D W h a.1 hP.1) (C.hasPoints_enlarge D W h a.2 hP.2)
    refine ⟨U,h.trans k,fun P hp => ?_⟩
    rw [C.enlarge_comp D U h k W P.1,C.enlarge_comp D U h k W P.2]
    rcases List.mem_cons.1 hp with e | hp
    · subst P
      exact ⟨v,hv⟩
    · obtain ⟨u,hu⟩ := ev P hp
      exact ⟨u,D.value_enlarge U W stable k u _ _ hu⟩

#print axioms value_enlarge
#print axioms exists_values_enlarge

end CasselsTateStageRepresentationScratch.PointStage
