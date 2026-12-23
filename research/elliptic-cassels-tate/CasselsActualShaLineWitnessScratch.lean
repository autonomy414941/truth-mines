import CasselsActualShaFiniteTwistsScratch
import CasselsCorrectedLineCocycleScratch

set_option autoImplicit false
noncomputable section

namespace CasselsActualShaLineWitnessScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsGlobalPointFiniteStageScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsNativeShaFiniteRepresentationScratch CasselsFiniteTwistLocalTrivialityScratch
open CasselsWeierstrassCompletionTwistScratch CasselsActualShaFiniteTwistsScratch
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsFiniteLineScalarBoundaryScratch CasselsCorrectedLineCocycleScratch
open CasselsCasselsTateScalarObstructionScratch CasselsScalarObstructionFiniteTwistsScratch
open CasselsNativeUnitPrimitiveScratch
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] qbAlg stageDecidableEq

/-- A scalar correction of the explicit rational line cochain.
This is precisely a native twisted cocycle, via `lineH2Cocycle`. -/
def HasCorrectedLine {K F : Type} [Field K] [Field F] [Algebra K F]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (a b : PointCocycle W (MonoidHom.id Gal(F/K))) : Prop :=
  letI := rationalUnitAction W a
  let M := Affine.FunctionField (W.baseChange F)
  ∃ t : Gal(F/K) → Gal(F/K) → Fˣ, ∀ g h k,
    differential2 (MulDistribMulAction.toMulAut Gal(F/K) Mˣ)
      (fun s z => lineCochain W (MonoidHom.id Gal(F/K)) a b s z /
        Units.map (algebraMap F M).toMonoidHom (t s z)) g h k = 1

section FiniteStage

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]

/-- The finite geometric scalar boundary and the actual idèlic
primitive construction yield the corrected rational cocycle.
There is no input asserting that absolute H³ vanishes. -/
theorem exists_corrected_line_on_cyclic_compositum
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (h : K ≤ C) [(GKrel K C).Normal] :
    letI := incAlg h
    letI := galoisRel h
    ∀ a b : PointCocycle W (MonoidHom.id Gal(C/K)),
      (∀ w : Place C, hasLocalTwistedPoint W a w) →
      ∃ χ : GalChar K,
        let T := (χ.baseChange h).H
        letI := incAlg (h.trans (χ.baseChange h).le_H)
        letI := tower_inc h (χ.baseChange h).le_H
        letI := auxiliaryNormal h χ
        letI := galoisRel (h.trans (χ.baseChange h).le_H)
        HasCorrectedLine W (extendPointCocycle W (T := T) a) (extendPointCocycle W (T := T) b) := by
  letI := incAlg h
  letI := galoisRel h
  letI := tower_qb h
  letI : IsGalois K qbar := IsGalois.tower_top_of_isGalois ℚ _ _
  intro a b ha
  let ν := IsScalarTower.toAlgHom K C qbar
  obtain ⟨u,hu⟩ := exists_finite_line_scalar_boundary W ν a b
  let r (v : Place K) : Place.Above (algebraMap K C) v := Classical.arbitrary _
  obtain ⟨χ,hχ⟩ := scalar_primitive_of_finite_locally_trivial_twist W h a r
    (fun v => ha (r v).val) (lineCochain W (MonoidHom.id Gal(C/K)) a b) u hu
  refine ⟨χ,?_⟩
  let T := (χ.baseChange h).H
  letI := incAlg (h.trans (χ.baseChange h).le_H)
  letI := tower_inc h (χ.baseChange h).le_H
  letI := auxiliaryNormal h χ
  letI := galoisRel (h.trans (χ.baseChange h).le_H)
  obtain ⟨t,ht⟩ := hχ
  exact ⟨fun g h => (show Additive Tˣ from t g h).toMul,
    corrected_line_differential W a b u hu (fun g h => t g h) ht⟩

end FiniteStage

section Tower

variable {K C T : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField T]
variable (W : WeierstrassCurve K) [W.IsElliptic]

private theorem quotient_restrictRel (h : K ≤ C) (j : C ≤ T)
    [(GKrel K C).Normal] [(GKrel K T).Normal] (g : GK K) :
    letI := incAlg h
    letI := incAlg j
    letI := incAlg (h.trans j)
    letI := tower_inc h j
    letI := galoisRel h
    AlgEquiv.restrictNormalHom C (restrictRel (h.trans j) g) = restrictRel h g := by
  letI := incAlg h
  letI := incAlg j
  letI := incAlg (h.trans j)
  letI := tower_inc h j
  letI := galoisRel h
  apply AlgEquiv.ext
  intro c
  apply Subtype.ext
  have e := AlgEquiv.restrictNormal_commutes (restrictRel (h.trans j) g) C c
  have e' := congrArg (fun t : T => (t : ℂ)) e
  change ((AlgEquiv.restrictNormalHom C (restrictRel (h.trans j) g) c : C) : ℂ) =
    ((restrictRel (h.trans j) g (inc j c) : T) : ℂ) at e'
  rw [e',coe_restrictRel,coe_restrictRel]
  rfl

private theorem pointInclusion_extend (h : K ≤ C) (j : C ≤ T)
    [(GKrel K C).Normal] [(GKrel C T).Normal] [(GKrel K T).Normal] :
    letI := incAlg h
    letI := galoisRel h
    letI := incAlg j
    letI := galoisRel j
    letI := incAlg (h.trans j)
    letI := tower_inc h j
    letI := galoisRel (h.trans j)
    ∀ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)), ∀ g : GK K,
      pointInclusion W (h.trans j)
        ((extendPointCocycle W.toAffine (T := T) a).toFun (restrictRel (h.trans j) g)) =
        pointInclusion W h (a.toFun (restrictRel h g)) := by
  letI := incAlg h
  letI := galoisRel h
  letI := incAlg j
  letI := galoisRel j
  letI := incAlg (h.trans j)
  letI := tower_inc h j
  letI := galoisRel (h.trans j)
  letI := tower_qb h
  letI := tower_qb (h.trans j)
  intro a g
  let e := IsScalarTower.toAlgHom K C T
  let i := IsScalarTower.toAlgHom K T qbar
  let i₀ := IsScalarTower.toAlgHom K C qbar
  have he : i.comp e = i₀ := by ext c; rfl
  have hq := quotient_restrictRel h j g
  change Point.map i (Point.map e (a.toFun (AlgEquiv.restrictNormalHom C (restrictRel (h.trans j) g)))) =
    Point.map i₀ (a.toFun (restrictRel h g))
  rw [hq,Point.map_map,he]

end Tower

variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- A pair of genuine all-place Sha classes has a single finite
Galois stage where the original representatives have all local points
and where the rational line lift has an actual scalar correction. -/
theorem exists_actual_Sha_corrected_line (x y : pointSha K W) :
    ∃ z z' : cocycles₁ (pointRep W),
      H1π (pointRep W) z =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) x.val).val ∧
      H1π (pointRep W) z' =
        (discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W) y.val).val ∧
      ∃ T : IntermediateField ℚ ℂ, ∃ hT : NumberField T, ∃ j : K ≤ T, ∃ hn : (GKrel K T).Normal,
        letI := hT
        letI := hn
        letI := incAlg j
        letI := galoisRel j
        ∃ a b : PointCocycle W.toAffine (MonoidHom.id Gal(T/K)),
          (∀ g : GK K, pointInclusion W j (a.toFun (restrictRel j g)) = z g) ∧
          (∀ g : GK K, pointInclusion W j (b.toFun (restrictRel j g)) = z' g) ∧
          (∀ w : Place T, hasLocalTwistedPoint W.toAffine a w ∧ hasLocalTwistedPoint W.toAffine b w) ∧
          HasCorrectedLine W.toAffine a b := by
  obtain ⟨z,z',hz,hz',C,hC,h,hN,a,b,ha,hb,hPoints⟩ :=
    exists_common_locally_trivial_finite_Sha_twists K W x y
  letI := hC
  letI := hN
  letI := incAlg h
  letI := galoisRel h
  obtain ⟨χ,hχ⟩ := exists_corrected_line_on_cyclic_compositum W.toAffine h a b
    (fun w => (hPoints w).1)
  let T := (χ.baseChange h).H
  let j : C ≤ T := (χ.baseChange h).le_H
  letI := incAlg j
  letI := galoisRel j
  letI := incAlg (h.trans j)
  letI := tower_inc h j
  letI := auxiliaryNormal h χ
  letI := galoisRel (h.trans j)
  let a' := extendPointCocycle W.toAffine (T := T) a
  let b' := extendPointCocycle W.toAffine (T := T) b
  have ha' (g : GK K) : pointInclusion W (h.trans j) (a'.toFun (restrictRel (h.trans j) g)) = z g :=
    (pointInclusion_extend W h j a g).trans (ha g)
  have hb' (g : GK K) : pointInclusion W (h.trans j) (b'.toFun (restrictRel (h.trans j) g)) = z' g :=
    (pointInclusion_extend W h j b g).trans (hb g)
  refine ⟨z,z',hz,hz',T,inferInstance,h.trans j,inferInstance,a',b',ha',hb',?_,hχ⟩
  intro w
  let v := w.comap (algebraMap K T)
  exact ⟨finite_twistPoint_of_absolute_coboundary W (h.trans j) z a' ha' v w rfl
      (native_Sha_point_local_coboundary K W x z hz v),
    finite_twistPoint_of_absolute_coboundary W (h.trans j) z' b' hb' v w rfl
      (native_Sha_point_local_coboundary K W y z' hz' v)⟩

#print axioms exists_corrected_line_on_cyclic_compositum
#print axioms exists_actual_Sha_corrected_line

end CasselsActualShaLineWitnessScratch
