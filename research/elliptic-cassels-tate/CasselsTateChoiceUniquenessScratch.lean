import CasselsTateStageEvaluationScratch
import CasselsTateCommonStageRepresentationScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateChoiceUniquenessScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsGlobalPointFiniteStageScratch CasselsTateCommonGeometricStageScratch
open CasselsTateActualValueScratch CasselsTateStageRepresentationScratch
open CasselsTateCommonStageRepresentationScratch
open CasselsTateStageRepresentationScratch.PointStage CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] qbAlg stageDecidableEq

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

private theorem translations_value (stable : InflationStable W) (C : PointStage K)
    (a b : C.Cocycles W) (P Q : C.Points W) (v v' : rationalModIntegers)
    (ha' : C.HasPoints W (C.translate W a P))
    (hb : C.HasPoints W b)
    (hv : C.Value W v a b)
    (hv' : C.Value W v' (C.translate W a P) (C.translate W b Q)) : v' = v := by
  let a' := C.translate W a P
  let q := C.coboundary W Q
  let pairs := [(a',b),(a',q)]
  have hl : ∀ R ∈ pairs, C.HasPoints W R.1 ∧ C.HasPoints W R.2 := by
    intro R hR
    rcases List.mem_cons.1 hR with e | hR
    · subst R
      exact ⟨ha',hb⟩
    · have e : R = (a',q) := List.mem_singleton.1 hR
      subst R
      exact ⟨ha',C.hasPoints_coboundary W Q⟩
  obtain ⟨T,h,ev⟩ := C.exists_values_enlarge W stable pairs hl
  obtain ⟨m,hm⟩ := ev (a',b) (by simp [pairs])
  obtain ⟨n,hn⟩ := ev (a',q) (by simp [pairs])
  let A := C.enlarge T h W a
  let A' := C.enlarge T h W a'
  let B := C.enlarge T h W b
  let P' := C.liftPoint T h W P
  let Q' := C.liftPoint T h W Q
  have eA : A' = T.translate W A P' := C.enlarge_translate T W h a P
  have eB : C.enlarge T h W (C.translate W b Q) = T.translate W B Q' :=
    C.enlarge_translate T W h b Q
  have eq : C.enlarge T h W q = T.coboundary W Q' := C.enlarge_coboundary T W h Q
  have hv₁ : T.Value W v A B := C.value_enlarge T W stable h v a b hv
  have hv₂ : T.Value W v' A' (T.translate W B Q') := by
    rw [← eB]
    exact C.value_enlarge T W stable h v' a' (C.translate W b Q) hv'
  have hn' : T.Value W n A' (T.coboundary W Q') := by
    rw [← eq]
    exact hn
  have haT : T.HasPoints W A' := C.hasPoints_enlarge T W h a' ha'
  have haT' : T.HasPoints W (T.translate W A P') := eA ▸ haT
  have hm' : T.Value W m (T.translate W A P') B := eA ▸ hm
  have hmV := T.first_translate_value W A B P' v m haT' hv₁ hm'
  have hvM := T.second_translate_value W A' B Q' m v' n haT hm hv₂ hn'
  exact hvM.trans hmV

/-- The all-place cochain sum on actual continuous Sha does not depend
on either representative, the finite splitting stage, the global
correction, or the local scalar lifts. -/
theorem casselsTate_value_unique (stable : InflationStable W) {x y : pointSha K W} {v v' : rationalModIntegers}
    (hv : IsCasselsTateValue W x y v) (hv' : IsCasselsTateValue W x y v') : v = v' := by
  obtain ⟨C,a,b,hx,hy,ha,hb,e⟩ := pack_stage_value W hv
  obtain ⟨D,a',b',hx',hy',ha',hb',e'⟩ := pack_stage_value W hv'
  obtain ⟨T,h,k,P,Q,eP,eQ⟩ := common_translate W C D x y a b a' b' hx hy hx' hy'
  let A := C.enlarge T h W a
  let B := C.enlarge T h W b
  have ht₀ : T.Value W v A B := C.value_enlarge T W stable h v a b e
  have ht₁ : T.Value W v' (T.translate W A P) (T.translate W B Q) := by
    rw [← eP,← eQ]
    exact D.value_enlarge T W stable k v' a' b' e'
  have hA : T.HasPoints W (T.translate W A P) := eP ▸ D.hasPoints_enlarge T W k a' ha'
  have hB : T.HasPoints W B := C.hasPoints_enlarge T W h b hb
  exact (translations_value W stable T A B P Q v v' hA hB ht₀ ht₁).symm

theorem casselsTate_existsUnique (stable : InflationStable W) (x y : pointSha K W) : ∃! v, IsCasselsTateValue W x y v := by
  obtain ⟨v,hv⟩ := exists_casselsTate_value W x y
  exact ⟨v,hv,fun _ hw => casselsTate_value_unique W stable hw hv⟩

theorem exists_sha_stage_rep (x : pointSha K W) :
    ∃ C : PointStage K, ∃ a : C.Cocycles W, C.RepOf W x a ∧ C.HasPoints W a := by
  obtain ⟨_,hv⟩ := exists_casselsTate_value W x x
  obtain ⟨C,a,_,h,_,hl,_,_⟩ := pack_stage_value W hv
  exact ⟨C,a,h,hl⟩


#print axioms casselsTate_value_unique
#print axioms casselsTate_existsUnique

end CasselsTateChoiceUniquenessScratch
