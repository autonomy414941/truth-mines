import CasselsTateStageRepresentationScratch
import CasselsTateFurtherEvaluationScratch
import CasselsTateStageGaugeSumScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateStageRepresentationScratch.PointStage

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateActualValueScratch CasselsTateFurtherEvaluationScratch CasselsTateStagePointTowerScratch
open CasselsTateNativeCompletionTowerScratch CasselsTateStageGaugeSumScratch
open CasselsTateCoherentArchLiftScratch CasselsTateNativeResidualFamilyScratch
open CasselsTateSameStagePairingScratch CasselsTateSameStageRightScratch CasselsTateDiagonalLineScratch
open CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] qbAlg

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (C T : PointStage K) (W : WeierstrassCurve K) [W.IsElliptic]

theorem hasPoints_enlarge (h : C.field ≤ T.field)
    (a : C.Cocycles W) (ha : C.HasPoints W a) : T.HasPoints W (C.enlarge T h W a) := by
  letI := incAlg h
  letI : IsScalarTower K C.field T.field := tower_inc C.le h
  letI : IsGalois C.field T.field := IsGalois.tower_top_of_isGalois K C.field T.field
  intro w
  exact localPoint_of_inflation (K := K) (C := C.field) (T := T.field) (u := w) W.toAffine a (ha _)

theorem exists_value_enlarge (a b : C.Cocycles W) (ha : C.HasPoints W a) (hb : C.HasPoints W b) :
    ∃ D : PointStage K, ∃ h : C.field ≤ D.field,
      ∃ v, D.Value W v (C.enlarge D h W a) (C.enlarge D h W b) := by
  obtain ⟨D,hD,h,hn,v,hv⟩ := exists_further_line_value W C.le a b (fun w => ⟨ha w,hb w⟩)
  let B : PointStage K := ⟨D,hD,C.le.trans h,hn⟩
  exact ⟨B,h,v,hv⟩

theorem stageValue_isCasselsTate (x y : pointSha K W) (v : rationalModIntegers)
    (a b : C.Cocycles W) (hx : C.RepOf W x a) (hy : C.RepOf W y b)
    (ha : C.HasPoints W a) (hb : C.HasPoints W b) (e : C.Value W v a b) :
    IsCasselsTateValue W x y v :=
  ⟨C.field,C.numberField,C.le,C.normal,a,b,hx,hy,(fun w => ⟨ha w,hb w⟩),e⟩

theorem pack_stage_value {x y : pointSha K W} {v : rationalModIntegers}
    (h : IsCasselsTateValue W x y v) :
    ∃ C : PointStage K, ∃ a b : C.Cocycles W,
      C.RepOf W x a ∧ C.RepOf W y b ∧ C.HasPoints W a ∧ C.HasPoints W b ∧ C.Value W v a b := by
  obtain ⟨C,hC,h,hn,a,b,hx,hy,hl,hv⟩ := h
  let D : PointStage K := ⟨C,hC,h,hn⟩
  exact ⟨D,a,b,hx,hy,(fun w => (hl w).1),(fun w => (hl w).2),hv⟩

theorem enlarge_translate (h : C.field ≤ T.field) (a : C.Cocycles W) (Q : C.Points W) :
    C.enlarge T h W (C.translate W a Q) =
      T.translate W (C.enlarge T h W a) (C.liftPoint T h W Q) := by
  letI := incAlg h
  letI : IsScalarTower K C.field T.field := tower_inc C.le h
  letI : IsGalois C.field T.field := IsGalois.tower_top_of_isGalois K C.field T.field
  exact extend_translate (K := K) (C := C.field) (T := T.field) W.toAffine a Q

theorem enlarge_coboundary (h : C.field ≤ T.field) (Q : C.Points W) :
    C.enlarge T h W (C.coboundary W Q) = T.coboundary W (C.liftPoint T h W Q) := by
  letI := incAlg h
  letI : IsScalarTower K C.field T.field := tower_inc C.le h
  letI : IsGalois C.field T.field := IsGalois.tower_top_of_isGalois K C.field T.field
  exact extend_pointCoboundary (K := K) (C := C.field) (T := T.field) W.toAffine Q

theorem enlarge_add (h : C.field ≤ T.field) (a b : C.Cocycles W) :
    C.enlarge T h W (C.add W a b) = T.add W (C.enlarge T h W a) (C.enlarge T h W b) := by
  letI := incAlg h
  letI : IsScalarTower K C.field T.field := tower_inc C.le h
  letI : IsGalois C.field T.field := IsGalois.tower_top_of_isGalois K C.field T.field
  exact extend_add (K := K) (C := C.field) (T := T.field) W.toAffine a b

theorem diagonal_value_zero (a : C.Cocycles W) :
    C.Value W 0 a a := by
  letI := tower_qb C.le
  letI : IsGalois K qbar := IsGalois.tower_top_of_isGalois ℚ _ _
  let ν := IsScalarTower.toAlgHom K C.field qbar
  let lift := coherentArchLift C.le
  obtain ⟨t,f,hf,hzero⟩ := exists_diagonal_line_coboundary W.toAffine ν a
  exact ⟨f,t,(fun _ => 0),hf,fun v =>
    zero_residual_of_zero_class W.toAffine a f (nativeUpperPlace C.le lift v) hzero,
    zero_lineSum C.le lift⟩

theorem first_translate_value (a b : C.Cocycles W) (Q : C.Points W)
    (v v' : rationalModIntegers) (ha : C.HasPoints W (C.translate W a Q))
    (h : C.Value W v a b) (h' : C.Value W v' (C.translate W a Q) b) : v' = v :=
  first_translation_value_independent W C.le v v' a b Q ha h h'

theorem second_translate_value (a b : C.Cocycles W) (Q : C.Points W)
    (v v' u : rationalModIntegers) (ha : C.HasPoints W a)
    (h : C.Value W v a b) (h' : C.Value W v' a (C.translate W b Q))
    (h₀ : C.Value W u a (C.coboundary W Q)) : v' = v :=
  second_translation_value_independent W C.le v v' u a b Q ha h h' h₀

#print axioms hasPoints_enlarge
#print axioms exists_value_enlarge
#print axioms diagonal_value_zero
#print axioms first_translate_value
#print axioms second_translate_value

end CasselsTateStageRepresentationScratch.PointStage
