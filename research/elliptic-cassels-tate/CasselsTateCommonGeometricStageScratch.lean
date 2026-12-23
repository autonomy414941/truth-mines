import CasselsTateActualShaResiduesScratch
import CasselsTateGaugeTranslationScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateCommonGeometricStageScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsGlobalPointFiniteStageScratch
open CasselsTateGaugeTranslationScratch CasselsCorrectedLineCocycleScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] qbAlg stageDecidableEq

section Common

variable {K C D : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField D]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- Enlarge any two finite stages so that two actual geometric
point translations are defined there, with no torsion restriction. -/
theorem exists_common_stage_with_points (h : K ≤ C) (j : K ≤ D) (P Q : GeometricPoints W) :
    ∃ T : IntermediateField ℚ ℂ, ∃ hT : NumberField T, ∃ k : K ≤ T,
      ∃ hn : (GKrel K T).Normal, C ≤ T ∧ D ≤ T ∧
        letI := hT
        letI := incAlg k
        ∃ P₀ Q₀ : (W.toAffine.baseChange T).Point,
          pointInclusion W k P₀ = P ∧ pointInclusion W k Q₀ = Q := by
  let U : Set (GK K) := ((GKrel K C : Set (GK K)) ∩ (GKrel K D : Set (GK K))) ∩
    ({g | pointGaloisMap W g P = P} ∩ {g | pointGaloisMap W g Q = Q})
  have hO : IsOpen U :=
    ((isOpen_GKrel (K := K) (L := C)).inter (isOpen_GKrel (K := K) (L := D))).inter
      (((locallyConstant_pointOrbit W P) {x | x = P}).inter
        ((locallyConstant_pointOrbit W Q) {x | x = Q}))
  have hU : 1 ∈ U := ⟨⟨Subgroup.one_mem _,Subgroup.one_mem _⟩,
    ⟨pointGaloisMap_one W P,pointGaloisMap_one W Q⟩⟩
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO hU
  obtain ⟨T,hT,k,hEq⟩ := exists_GKrel_eq N.toSubgroup N.isOpen
  letI := hT
  have hn : (GKrel K T).Normal := by rw [hEq]; infer_instance
  letI := incAlg k
  have below (g : GK K) (hg : g ∈ GKrel K T) : g ∈ U := by
    rw [hEq] at hg
    exact hN hg
  have hC : C ≤ T := (GKrel_le_iff (M := C) k).1 (fun _ hg => (below _ hg).1.1)
  have hD : D ≤ T := (GKrel_le_iff (M := D) k).1 (fun _ hg => (below _ hg).1.2)
  obtain ⟨P₀,hP⟩ := exists_point_of_relative_fixed W k P
    (fun g => (below (Subgroup.inclusion (GK_antitone k) g) g.prop).2.1)
  obtain ⟨Q₀,hQ⟩ := exists_point_of_relative_fixed W k Q
    (fun g => (below (Subgroup.inclusion (GK_antitone k) g) g.prop).2.2)
  exact ⟨T,hT,k,hn,hC,hD,P₀,Q₀,hP,hQ⟩

end Common

section Gauge

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable (W : WeierstrassCurve K) [W.IsElliptic] (j : K ≤ C) [(GKrel K C).Normal]

private theorem actualPointInclusion_action (g : GK K) :
    letI := incAlg j
    ∀ P : (W.toAffine.baseChange C).Point,
      pointInclusion W j (pointCoeff W.toAffine (restrictRel j g) P) =
        pointGaloisMap W g (pointInclusion W j P) := by
  letI := incAlg j
  letI := tower_qb j
  let ν := IsScalarTower.toAlgHom K C qbar
  intro P
  have he : ν.comp (restrictRel j g).toAlgHom = (GKEquiv K g).toAlgHom.comp ν := by
    apply AlgHom.ext
    intro y
    exact inclAlg_restrictRel j g y
  change Point.map ν (Point.map (restrictRel j g).toAlgHom P) =
    Point.map (GKEquiv K g).toAlgHom (Point.map ν P)
  rw [Point.map_map,Point.map_map,he]

def geometricValue (z : cocycles₁ (pointRep W)) (g : GK K) : GeometricPoints W := z g

private theorem geometric_formula_decEq (d₁ d₂ : DecidableEq qbar)
    (P Q R : GeometricPoints W) :
    (letI := d₁; P+Q-R) = (letI := d₂; P+Q-R) := by
  cases Subsingleton.elim d₁ d₂
  rfl

theorem sameCocycle_class_query (z y : cocycles₁ (pointRep W)) (h : H1π (pointRep W) z = H1π (pointRep W) y) :
    ∃ Q : GeometricPoints W, ∀ g : GK K, geometricValue W y g =
      geometricValue W z g + Q - pointGaloisMap W g Q := by
  obtain ⟨q,hQ⟩ := (H1π_eq_iff z y).1 h
  let Q : GeometricPoints W := q
  refine ⟨Q,fun g => ?_⟩
  have e := congrFun hQ g
  change (pointRep W).ρ g q - q = z g - y g at e
  have ee : y g = z g + q - (pointRep W).ρ g q := by
    calc
      y g = z g - (z g - y g) := by abel
      _ = z g - ((pointRep W).ρ g q - q) := by rw [e]
      _ = z g + q - (pointRep W).ρ g q := by abel
  let d : DecidableEq qbar := fun a b => @Subtype.instDecidableEq ℂ _ Complex.instDecidableEq a b
  have ef : geometricValue W y g =
      (letI := d; geometricValue W z g + Q - pointGaloisMap W g Q) := ee
  exact ef.trans (geometric_formula_decEq W d (stageDecidableEq qbar)
    (geometricValue W z g) Q (pointGaloisMap W g Q))

theorem translatedCocycle_of_absolute_difference :
    letI := incAlg j
    letI := galoisRel j
    ∀ (a b : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)))
      (Q : (W.toAffine.baseChange C).Point),
      (∀ g : GK K, pointInclusion W j (b.toFun (restrictRel j g)) =
        pointInclusion W j (a.toFun (restrictRel j g)) + pointInclusion W j Q -
          pointGaloisMap W g (pointInclusion W j Q)) →
      b = translatedCocycle W.toAffine (MonoidHom.id Gal(C/K)) a Q := by
  letI := incAlg j
  letI := galoisRel j
  intro a b Q h
  have he (s : Gal(C/K)) : b.toFun s =
      (translatedCocycle W.toAffine (MonoidHom.id Gal(C/K)) a Q).toFun s := by
    obtain ⟨g,rfl⟩ := restrictRel_surjective j s
    apply pointInclusion_injective W j
    simp only [translatedCocycle,map_sub,map_add,MonoidHom.id_apply,actualPointInclusion_action]
    exact h g
  cases a
  cases b
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext he

end Gauge

#print axioms exists_common_stage_with_points
#print axioms sameCocycle_class_query
#print axioms translatedCocycle_of_absolute_difference

end CasselsTateCommonGeometricStageScratch
