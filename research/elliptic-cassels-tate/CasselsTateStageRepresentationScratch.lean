import CasselsTateValueRepTowerScratch
import CasselsTateSecondRepresentativeScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateStageRepresentationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsGlobalPointFiniteStageScratch CasselsTateActualValueScratch
open CasselsTateGaugeTranslationScratch CasselsTateSecondRepresentativeScratch
open CasselsTateRightAdditivityScratch CasselsTateValueRepTowerScratch
open CasselsCorrectedLineCocycleScratch CasselsLocalScalarFiniteDescentScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsRationalCircleTorsionScratch
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] qbAlg stageDecidableEq completionAlg

variable (K : IntermediateField ℚ ℂ) [NumberField K]

/-- An actual finite normal subfield of the fixed algebraic numbers,
containing the coefficient field of the given Weierstrass curve. -/
structure PointStage where
  field : IntermediateField ℚ ℂ
  numberField : NumberField field
  le : K ≤ field
  normal : (GKrel K field).Normal

namespace PointStage

variable {K}
variable (C D T : PointStage K)

instance : NumberField C.field := C.numberField
instance : (GKrel K C.field).Normal := C.normal
instance : Algebra K C.field := incAlg C.le
instance : IsGalois K C.field := galoisRel C.le

abbrev Points (W : WeierstrassCurve K) := (W.toAffine.baseChange C.field).Point
abbrev Cocycles (W : WeierstrassCurve K) :=
  PointCocycle W.toAffine (MonoidHom.id Gal(C.field/K))
abbrev HasPoints (W : WeierstrassCurve K) (a : C.Cocycles W) :=
  ∀ w : Place C.field, hasLocalTwistedPoint W.toAffine a w
abbrev RepOf (W : WeierstrassCurve K) (x : pointSha K W) (a : C.Cocycles W) :=
  Represents W C.le x a
abbrev Value (W : WeierstrassCurve K) [W.IsElliptic] (v : rationalModIntegers) (a b : C.Cocycles W) :=
  IsLineValue W C.le v a b

def enlarge (h : C.field ≤ T.field) (W : WeierstrassCurve K) [W.IsElliptic] (a : C.Cocycles W) :
    T.Cocycles W :=
  letI := incAlg h
  letI : IsScalarTower K C.field T.field :=
    show letI := incAlg C.le; letI := incAlg h; letI := incAlg T.le; IsScalarTower K C.field T.field
    from tower_inc C.le h
  letI : IsGalois C.field T.field := IsGalois.tower_top_of_isGalois K C.field T.field
  extendPointCocycle (K := K) (C := C.field) (T := T.field) W.toAffine a

def liftPoint (h : C.field ≤ T.field) (W : WeierstrassCurve K) [W.IsElliptic] (P : C.Points W) :
    T.Points W :=
  letI := incAlg h
  letI : IsScalarTower K C.field T.field :=
    show letI := incAlg C.le; letI := incAlg h; letI := incAlg T.le; IsScalarTower K C.field T.field
    from tower_inc C.le h
  Point.map (W' := W.toAffine) (coefficientInclusion (K := K) (C := C.field) (T := T.field)) P

theorem inclusion_enlarge (h : C.field ≤ T.field) (W : WeierstrassCurve K) [W.IsElliptic]
    (a : C.Cocycles W) (g : GK K) :
    pointInclusion W T.le ((C.enlarge T h W a).toFun (restrictRel T.le g)) =
      pointInclusion W C.le (a.toFun (restrictRel C.le g)) :=
  pointInclusion_extend W C.le h a g

theorem cocycle_ext (W : WeierstrassCurve K)
    {a b : C.Cocycles W} (h : ∀ g, a.toFun g = b.toFun g) : a = b := by
  cases a
  cases b
  change CasselsWeierstrassRestrictedTwistScratch.PointCocycle.mk _ _ =
    CasselsWeierstrassRestrictedTwistScratch.PointCocycle.mk _ _
  congr 1
  exact funext h

theorem enlarge_comp (h : C.field ≤ D.field) (k : D.field ≤ T.field)
    (W : WeierstrassCurve K) [W.IsElliptic] (a : C.Cocycles W) :
    C.enlarge T (h.trans k) W a = D.enlarge T k W (C.enlarge D h W a) := by
  apply cocycle_ext T W
  intro σ
  obtain ⟨g,rfl⟩ := restrictRel_surjective T.le σ
  apply pointInclusion_injective W T.le
  have h₁ := inclusion_enlarge C T (h.trans k) W a g
  have h₂ := inclusion_enlarge D T k W (C.enlarge D h W a) g
  have h₃ := inclusion_enlarge C D h W a g
  exact h₁.trans (h₃.symm.trans h₂.symm)

theorem repOf_enlarge (h : C.field ≤ T.field) (W : WeierstrassCurve K) [W.IsElliptic]
    (x : pointSha K W) (a : C.Cocycles W) (hx : C.RepOf W x a) :
    T.RepOf W x (C.enlarge T h W a) :=
  represents_extend W C.le h x a hx

variable (W : WeierstrassCurve K) [W.IsElliptic]

def translate (a : C.Cocycles W) (Q : C.Points W) : C.Cocycles W :=
  translatedCocycle W.toAffine (MonoidHom.id Gal(C.field/K)) a Q

def coboundary (Q : C.Points W) : C.Cocycles W :=
  pointCoboundary W.toAffine (MonoidHom.id Gal(C.field/K)) Q

def add (a b : C.Cocycles W) : C.Cocycles W :=
  addPointCocycle W.toAffine (MonoidHom.id Gal(C.field/K)) a b

theorem hasPoints_coboundary (Q : C.Points W) : C.HasPoints W (C.coboundary W Q) := by
  intro w
  let σ := MonoidHom.id Gal(C.field/K)
  let τ := completionAutHom (K := K) w
  let r := (stabilizer Gal(C.field/K) w).subtype
  let j := completionInclusion (K := K) w
  let a := C.coboundary W Q
  refine ⟨Point.map (W' := W.toAffine) j Q,?_⟩
  exact fixedTwistPoint_push W.toAffine σ τ r j
    (completionInclusion_equivariant (K := K) w) a Q (pointCoboundary_fixed W.toAffine σ Q)

theorem hasPoints_add (a b : C.Cocycles W)
    (ha : C.HasPoints W a) (hb : C.HasPoints W b) : C.HasPoints W (C.add W a b) := by
  intro w
  obtain ⟨P,hP⟩ := ha w
  obtain ⟨Q,hQ⟩ := hb w
  let j := completionInclusion (K := K) w
  let σ := completionAutHom (K := K) w
  let E := (W.toAffine.baseChange w.Completion).Point
  refine ⟨(show E from P) + Q,?_⟩
  intro g
  have hA := hP g
  have hB := hQ g
  have hL : (localCocycle W.toAffine (C.add W a b) w).toFun g =
      (localCocycle W.toAffine a w).toFun g + (localCocycle W.toAffine b w).toFun g :=
    (Point.map (W' := W.toAffine) j).map_add _ _
  change (localCocycle W.toAffine (C.add W a b) w).toFun g +
    pointCoeff W.toAffine (σ g) (P+Q) = P+Q
  rw [hL,map_add]
  calc
    _ = ((localCocycle W.toAffine a w).toFun g + pointCoeff W.toAffine (σ g) P) +
        ((localCocycle W.toAffine b w).toFun g + pointCoeff W.toAffine (σ g) Q) := by abel
    _ = _ := congrArg₂ (fun x y : E => x+y) hA hB

private theorem geometric_add_decEq (d₁ d₂ : DecidableEq qbar) (P Q : GeometricPoints W) :
    (letI := d₁; P+Q) = (letI := d₂; P+Q) := by
  cases Subsingleton.elim d₁ d₂
  rfl

theorem repOf_add (x y : pointSha K W) (a b : C.Cocycles W)
    (ha : C.RepOf W x a) (hb : C.RepOf W y b) : C.RepOf W (x+y) (C.add W a b) := by
  obtain ⟨z,hz,ez⟩ := ha
  obtain ⟨u,hu,eu⟩ := hb
  let p := H1π (pointRep W)
  let d := discreteH1Comparison (pointRep W) (locallyConstant_pointOrbit W)
  refine ⟨z+u,?_,fun g => ?_⟩
  · change p (z+u) = (d ((x+y).val)).val
    rw [map_add,hz,hu]
    exact (congrArg Subtype.val (d.map_add x.val y.val)).symm
  · have hC : (C.add W a b).toFun (restrictRel C.le g) =
        a.toFun (restrictRel C.le g) + b.toFun (restrictRel C.le g) := rfl
    have h₀ := congrArg (pointInclusion W C.le) hC
    have h₁ := (pointInclusion W C.le).map_add (a.toFun (restrictRel C.le g))
      (b.toFun (restrictRel C.le g))
    let d : DecidableEq qbar := fun p q => @Subtype.instDecidableEq ℂ _ Complex.instDecidableEq p q
    let P : GeometricPoints W := z g
    let Q : GeometricPoints W := u g
    have hz' : (letI := d; P+Q) = (show GeometricPoints W from (z+u) g) := rfl
    have h₂ : (letI := stageDecidableEq qbar;
        pointInclusion W C.le (a.toFun (restrictRel C.le g)) +
          pointInclusion W C.le (b.toFun (restrictRel C.le g))) =
        (letI := stageDecidableEq qbar; P+Q) := by
      letI := stageDecidableEq qbar
      exact congrArg₂ (fun x y : GeometricPoints W => x+y) (ez g) (eu g)
    exact h₀.trans (h₁.trans (h₂.trans ((geometric_add_decEq W (stageDecidableEq qbar) d P Q).trans hz')))

end PointStage

#print axioms PointStage.inclusion_enlarge
#print axioms PointStage.repOf_enlarge
#print axioms PointStage.hasPoints_coboundary
#print axioms PointStage.hasPoints_add
#print axioms PointStage.repOf_add

end CasselsTateStageRepresentationScratch
