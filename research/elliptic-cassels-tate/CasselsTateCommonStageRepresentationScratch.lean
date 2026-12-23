import CasselsTateStageRepresentationScratch
import CasselsTateCommonGeometricStageScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateCommonStageRepresentationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsGlobalPointFiniteStageScratch CasselsTateCommonGeometricStageScratch
open CasselsTateActualValueScratch CasselsTateStageRepresentationScratch
open CasselsTateStageRepresentationScratch.PointStage CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] qbAlg stageDecidableEq

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- Representatives of the same absolute classes become related by
actual point translations on a common finite normal field. -/
theorem common_translate (C D : PointStage K) (x y : pointSha K W)
    (a b : C.Cocycles W) (a' b' : D.Cocycles W)
    (ha : C.RepOf W x a) (hb : C.RepOf W y b)
    (ha' : D.RepOf W x a') (hb' : D.RepOf W y b') :
    ∃ T : PointStage K, ∃ h : C.field ≤ T.field, ∃ k : D.field ≤ T.field,
      ∃ P Q : T.Points W,
        D.enlarge T k W a' = T.translate W (C.enlarge T h W a) P ∧
        D.enlarge T k W b' = T.translate W (C.enlarge T h W b) Q := by
  obtain ⟨z,hz,ez⟩ := ha
  obtain ⟨u,hu,eu⟩ := hb
  obtain ⟨z',hz',ez'⟩ := ha'
  obtain ⟨u',hu',eu'⟩ := hb'
  obtain ⟨P,hP⟩ := sameCocycle_class_query W z z' (hz.trans hz'.symm)
  obtain ⟨Q,hQ⟩ := sameCocycle_class_query W u u' (hu.trans hu'.symm)
  obtain ⟨U,hU,j,hn,h,k,P₀,Q₀,eP,eQ⟩ := exists_common_stage_with_points W C.le D.le P Q
  let T : PointStage K := ⟨U,hU,j,hn⟩
  refine ⟨T,h,k,P₀,Q₀,?_,?_⟩
  · apply translatedCocycle_of_absolute_difference W T.le
    intro g
    have h₁ := (D.inclusion_enlarge T k W a' g).trans (ez' g)
    have h₂ := (C.inclusion_enlarge T h W a g).trans (ez g)
    rw [h₁,h₂,show pointInclusion W T.le P₀ = P from eP]
    exact hP g
  · apply translatedCocycle_of_absolute_difference W T.le
    intro g
    have h₁ := (D.inclusion_enlarge T k W b' g).trans (eu' g)
    have h₂ := (C.inclusion_enlarge T h W b g).trans (eu g)
    rw [h₁,h₂,show pointInclusion W T.le Q₀ = Q from eQ]
    exact hQ g

theorem exists_upper_stage (C D : PointStage K) :
    ∃ T : PointStage K, C.field ≤ T.field ∧ D.field ≤ T.field := by
  let U : Set (GK K) := (GKrel K C.field : Set (GK K)) ∩ (GKrel K D.field : Set (GK K))
  have ho : IsOpen U := (isOpen_GKrel (K := K) (L := C.field)).inter
    (isOpen_GKrel (K := K) (L := D.field))
  have h1 : 1 ∈ U := ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  obtain ⟨E,hE,j,hEq⟩ := exists_GKrel_eq N.toSubgroup N.isOpen
  letI := hE
  have hn : (GKrel K E).Normal := by rw [hEq]; infer_instance
  let T : PointStage K := ⟨E,hE,j,hn⟩
  have hb (g : GK K) (hg : g ∈ GKrel K E) : g ∈ U := by
    rw [hEq] at hg
    exact hN hg
  exact ⟨T,(GKrel_le_iff (M := C.field) j).1 (fun g hg => (hb g hg).1),
    (GKrel_le_iff (M := D.field) j).1 (fun g hg => (hb g hg).2)⟩

#print axioms common_translate
#print axioms exists_upper_stage

end CasselsTateCommonStageRepresentationScratch
