module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisPoints
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TruthMines.Core.NumberTheory.Arith.Local.Coverage
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer

/-!
# Finite-level Selmer groups over Core number fields

The actual Kummer short exact sequence localizes to every finite and
infinite place. This module is the finite-level substrate for the
p-primary comparison in `Selmer.Primary`, not a separate novelty claim.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, X.4.2(a).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Filter
open scoped Classical Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open CategoryTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L]

def closureEmbedding : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
  IsAlgClosed.lift

def absRestrict :
    Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := (closureEmbedding K L).toAlgebra
  Field.absoluteGaloisGroup.mapOfAlgebra K L

def absAutOver (σ : Field.absoluteGaloisGroup L) :
    AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L :=
  (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from σ).restrictScalars K

theorem absRestrict_closureEmbedding
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    closureEmbedding K L (show AlgebraicClosure K from
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from absRestrict K L σ) x) =
      absAutOver K L σ (closureEmbedding K L x) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := (closureEmbedding K L).toAlgebra
  exact (absAutOver K L σ).restrictNormal_commutes (AlgebraicClosure K) x

def placeAbsRestrict (K : Type) [Field K] [NumberField K] (v : Place K) :
    Field.absoluteGaloisGroup v.Completion →ₜ* Field.absoluteGaloisGroup K :=
  absRestrict K v.Completion

def absPointRep (W : WeierstrassCurve K) : Rep ℤ (Field.absoluteGaloisGroup L) :=
  Rep.of {
    toFun σ := (Point.map (W' := W.toAffine) (absAutOver K L σ).toAlgHom).toIntLinearMap
    map_one' := LinearMap.ext fun P => Point.map_id P
    map_mul' g h := LinearMap.ext fun P =>
      (Point.map_map (absAutOver K L h).toAlgHom (absAutOver K L g).toAlgHom P).symm
  }

theorem absPointRep_locallyConstant (W : WeierstrassCurve K)
    (P : (W.toAffine⁄(AlgebraicClosure L)).Point) :
    IsLocallyConstant (fun g : Field.absoluteGaloisGroup L => (absPointRep K L W).ρ g P) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  cases P with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | some x y h =>
      have hx := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x)
        (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g)
      have hy := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic y)
        (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g)
      filter_upwards [hx,hy] with g' h₁ h₂
      change Point.map (absAutOver K L g').toAlgHom (Point.some x y h) =
        Point.map (absAutOver K L g).toAlgHom (Point.some x y h)
      change (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g') x =
        (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) x at h₁
      change (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g') y =
        (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) y at h₂
      rw [Point.map_some,Point.map_some,Point.some.injEq]
      exact ⟨h₁,h₂⟩

def conjugateKrull {F A B : Type} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B] [Algebra.IsAlgebraic F A] [Algebra.IsAlgebraic F B]
    (e : A ≃ₐ[F] B) : (A ≃ₐ[F] A) ≃ₜ* (B ≃ₐ[F] B) := by
  let E := AlgEquiv.autCongr e
  refine ⟨E, ?_, ?_⟩
  · change Continuous E
    refine continuous_krull_iff.mpr (fun x _ g => ?_)
    refine (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (e.symm x)) g).mono ?_
    intro σ hσ
    change e (σ (e.symm x)) = e (g (e.symm x))
    exact congrArg e hσ
  · change Continuous E.symm
    refine continuous_krull_iff.mpr (fun x _ g => ?_)
    refine (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (e x)) g).mono ?_
    intro σ hσ
    change e.symm (σ (e x)) = e.symm (g (e x))
    exact congrArg e.symm hσ

section LocalRational

variable [CharZero L]

theorem absPointDescends (W : WeierstrassCurve K)
    (P : (W.toAffine⁄(AlgebraicClosure L)).Point)
    (hP : ∀ g : Field.absoluteGaloisGroup L,
      Point.map (absAutOver K L g).toAlgHom P = P) :
    ∃ Q : (W.toAffine⁄L).Point, Point.baseChange L (AlgebraicClosure L) Q = P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
      have hxy (g : Field.absoluteGaloisGroup L) :
          (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) x = x ∧
          (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) y = y := by
        have e := hP g
        rw [Point.map_some,Point.some.injEq] at e
        exact e
      obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) x).2
        fun g => (hxy g).1
      obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) y).2
        fun g => (hxy g).2
      let u : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
      have hn : (W.toAffine⁄L).Nonsingular a b := by
        apply (W.toAffine.baseChange_nonsingular u.injective a b).1
        change (W.toAffine⁄(AlgebraicClosure L)).Nonsingular (algebraMap L _ a) (algebraMap L _ b)
        simpa only [ha,hb] using h
      refine ⟨Point.some a b hn,?_⟩
      simp only [Point.baseChange, Point.map_some, Algebra.ofId_apply, ha, hb]

def absBasePointsEquivInvariants (W : WeierstrassCurve K) :
    (W.toAffine⁄L).Point ≃+ (absPointRep K L W).ρ.invariants :=
  AddEquiv.ofBijective ((Point.baseChange (W' := W.toAffine) L (AlgebraicClosure L)).codRestrict
    ((absPointRep K L W).ρ.invariants).toAddSubgroup
    (fun P g => Point.map_baseChange (F := L)
      (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g).toAlgHom P))
    (by
      constructor
      · intro P Q h
        exact Point.map_injective (Algebra.ofId L (AlgebraicClosure L)) (congrArg Subtype.val h)
      · intro P
        obtain ⟨Q,hQ⟩ := absPointDescends K L W P.val (fun g => P.prop g)
        exact ⟨Q,Subtype.ext hQ⟩)

end LocalRational

section CorePlaceMap

open TruthMines.Core.NumberTheory.Arith.Local (placeCoverage)
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable (F : IntermediateField ℚ ℂ) [NumberField F]

attribute [local instance] qbAlg

local instance qbarTorsionFree : Module.IsTorsionFree F qbar := by
  refine ⟨fun a ha => ?_⟩
  intro x y h
  have ha₀ : a ≠ 0 := by
    intro h₀
    subst a
    exact zero_ne_one (ha.left (show (0 : F) * 0 = 0 * 1 by simp))
  have hn : algebraMap F qbar a ≠ 0 := fun h₀ =>
    ha₀ ((algebraMap F qbar).injective (by simpa using h₀))
  exact mul_left_cancel₀ hn (by simpa only [Algebra.smul_def] using h)

local instance qbarAlgebraic : Algebra.IsAlgebraic F qbar :=
  (placeCoverage.globalGalois F).1.isAlgebraic

def coreKrullEquiv : GK F ≃ₜ* (qbar ≃ₐ[F] qbar) :=
  Classical.choose (placeCoverage.globalGalois F).2

theorem coreKrullEquiv_apply (g : GK F) (x : qbar) :
    coreKrullEquiv F g x = (g : GQ) x :=
  Classical.choose_spec (placeCoverage.globalGalois F).2 g x

def closureToQbar : AlgebraicClosure F ≃ₐ[F] qbar := by
  letI : IsAlgClosure F qbar := (placeCoverage.globalGalois F).1
  exact IsAlgClosure.equiv F (AlgebraicClosure F) qbar

def toCoreAbs : Field.absoluteGaloisGroup F ≃ₜ* GK F := by
  letI : IsAlgClosure F qbar := (placeCoverage.globalGalois F).1
  exact (conjugateKrull (closureToQbar F)).trans (coreKrullEquiv F).symm

theorem toCoreAbs_apply (g : Field.absoluteGaloisGroup F) (x : qbar) :
    ((toCoreAbs F g : GK F) : GQ) x =
      closureToQbar F ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g)
        ((closureToQbar F).symm x)) := by
  calc
    ((toCoreAbs F g : GK F) : GQ) x = coreKrullEquiv F (toCoreAbs F g) x :=
      (coreKrullEquiv_apply F (toCoreAbs F g) x).symm
    _ = _ := by
      change coreKrullEquiv F ((coreKrullEquiv F).symm
        (conjugateKrull (closureToQbar F) g)) x = _
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl

def gkPlaceRestriction (v : Place F) :
    Field.absoluteGaloisGroup v.Completion →ₜ* GK F :=
  let e := toCoreAbs F
  let f : Field.absoluteGaloisGroup F →ₜ* GK F := ⟨e.toMulEquiv.toMonoidHom,e.continuous⟩
  f.comp (placeAbsRestrict F v)

def placeQbarMap (v : Place F) : qbar →ₐ[F] AlgebraicClosure v.Completion :=
  (closureEmbedding F v.Completion).comp (closureToQbar F).symm.toAlgHom

theorem placeQbarMap_commutes (v : Place F) (σ : Field.absoluteGaloisGroup v.Completion) :
    (placeQbarMap F v).comp (GKEquiv F (gkPlaceRestriction F v σ)).toAlgHom =
      (absAutOver F v.Completion σ).toAlgHom.comp (placeQbarMap F v) := by
  apply AlgHom.ext
  intro x
  change closureEmbedding F v.Completion
    ((closureToQbar F).symm (GKEquiv F (gkPlaceRestriction F v σ) x)) =
      absAutOver F v.Completion σ (closureEmbedding F v.Completion ((closureToQbar F).symm x))
  rw [GKEquiv_apply]
  change closureEmbedding F v.Completion
    ((closureToQbar F).symm (((toCoreAbs F (placeAbsRestrict F v σ) : GK F) : GQ) x)) = _
  rw [toCoreAbs_apply, AlgEquiv.symm_apply_apply]
  exact absRestrict_closureEmbedding F v.Completion σ ((closureToQbar F).symm x)

theorem placePointMap_intertwines (v : Place F) (W : WeierstrassCurve F)
    (σ : Field.absoluteGaloisGroup v.Completion) (P : GeometricPoints W) :
    Point.map (placeQbarMap F v) (Point.map (GKEquiv F (gkPlaceRestriction F v σ)).toAlgHom P) =
      Point.map (absAutOver F v.Completion σ).toAlgHom (Point.map (placeQbarMap F v) P) := by
  rw [Point.map_map,Point.map_map,placeQbarMap_commutes]

def placePointCoeff (v : Place F) (W : WeierstrassCurve F) :
    Rep.res (gkPlaceRestriction F v).toMonoidHom (pointRep W) ⟶
      absPointRep F v.Completion W :=
  Rep.ofHom ⟨(Point.map (W' := W.toAffine) (placeQbarMap F v)).toIntLinearMap, fun σ =>
    LinearMap.ext fun P => placePointMap_intertwines F v W σ P⟩

def placePointH1Map (v : Place F) (W : WeierstrassCurve F) :
    nativeH1 (pointRep W) ⟶ nativeH1 (absPointRep F v.Completion W) :=
  _root_.ContinuousCohomology.map (gkPlaceRestriction F v) (discreteTopHom (placePointCoeff F v W)) 1

end CorePlaceMap

section SelmerPackage

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable (F : IntermediateField ℚ ℂ) [NumberField F]

attribute [local instance] qbAlg

abbrev localPointTorsion (v : Place F) (W : WeierstrassCurve F) (n : ℕ) :=
  repTorsion (absPointRep F v.Completion W) n

def placeTorsionCoeff (v : Place F) (W : WeierstrassCurve F) (n : ℕ) :
    Rep.res (gkPlaceRestriction F v).toMonoidHom (WTorsion W n) ⟶
      localPointTorsion F v W n := by
  let φ := (placePointCoeff F v W).hom.toLinearMap
  let f : WTorsion W n →ₗ[ℤ] absPointRep F v.Completion W :=
    φ.comp (repTorsionInclusion (pointRep W) n).hom.toLinearMap
  refine Rep.ofHom ⟨f.codRestrict _ ?_, fun g => LinearMap.ext fun x => ?_⟩
  · intro x
    have h : n • x.val = 0 := x.prop
    change n • (φ x.val) = 0
    rw [← map_nsmul,h,map_zero]
  · apply Subtype.ext
    exact LinearMap.congr_fun ((placePointCoeff F v W).hom.isIntertwining' g) x.val

def placeTorsionH1Map (v : Place F) (W : WeierstrassCurve F) (n : ℕ) :
    nativeH1 (WTorsion W n) ⟶ nativeH1 (localPointTorsion F v W n) :=
  _root_.ContinuousCohomology.map (gkPlaceRestriction F v) (discreteTopHom (placeTorsionCoeff F v W n)) 1

theorem placeTorsionComm (v : Place F) (W : WeierstrassCurve F) (n : ℕ) :
    pointTorsionMap W n ≫ placePointH1Map F v W =
      placeTorsionH1Map F v W n ≫
        nativeCoeffMap (repTorsionInclusion (absPointRep F v.Completion W) n) := by
  unfold pointTorsionMap nativeCoeffMap placePointH1Map placeTorsionH1Map
  rw [← _root_.ContinuousCohomology.map_comp,← _root_.ContinuousCohomology.map_comp]
  rfl

theorem localPoint_nsmul_surjective (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) : Function.Surjective (fun P : absPointRep F v.Completion W => n • P) := by
  let : (W.toAffine⁄(AlgebraicClosure v.Completion)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap F (AlgebraicClosure v.Completion))).IsElliptic
  exact nsmul_surjective_algebraicallyClosed (W.toAffine⁄(AlgebraicClosure v.Completion)) n hn

def localPointKummerMap (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) :
    (W.toAffine⁄v.Completion).Point →ₗ[ℤ] nativeH1 (localPointTorsion F v W n) :=
  (nativeConnecting
    (multiplicationSequence_shortExact _ n (localPoint_nsmul_surjective F v W n hn))
    (repTorsion_locallyConstant _ n (absPointRep_locallyConstant F v.Completion W))
    (absPointRep_locallyConstant F v.Completion W)).comp
      (absBasePointsEquivInvariants F v.Completion W).toAddMonoidHom.toIntLinearMap

theorem localPointKummer_exact (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) :
    Function.Exact (localPointKummerMap F v W n hn)
      (nativeCoeffMap (repTorsionInclusion (absPointRep F v.Completion W) n)) := by
  let U := absPointRep F v.Completion W
  let h := absPointRep_locallyConstant F v.Completion W
  let ht := repTorsion_locallyConstant U n h
  let hs := multiplicationSequence_shortExact U n (localPoint_nsmul_surjective F v W n hn)
  let d := nativeConnecting hs ht h
  let β := absBasePointsEquivInvariants F v.Completion W
  have H := (nativeConnecting_exact hs ht h h).2.1
  intro z
  change _ ↔ ∃ P, d (β P) = z
  constructor
  · intro hz
    obtain ⟨b,hb⟩ := (H z).1 hz
    obtain ⟨P,rfl⟩ := β.surjective b
    exact ⟨P,hb⟩
  · rintro ⟨P,rfl⟩
    exact (H _).2 ⟨β P,rfl⟩

/-- The actual all-place kernel on continuous cohomology of geometric points. -/
def pointSha (W : WeierstrassCurve F) : AddSubgroup (nativeH1 (pointRep W)) where
  carrier := {x | ∀ v : Place F, placePointH1Map F v W x = 0}
  zero_mem' v := map_zero _
  add_mem' hx hy v := by rw [map_add, hx v, hy v, add_zero]
  neg_mem' hx v := by rw [map_neg, hx v, neg_zero]

/-- The finite-level Selmer subgroup, defined by the full local point classes. -/
def pointSelmerN (W : WeierstrassCurve F) (n : ℕ) : AddSubgroup (nativeH1 (WTorsion W n)) :=
  (pointSha F W).comap (pointTorsionMap W n).hom.toLinearMap.toAddMonoidHom

/-- The finite-level Selmer condition is membership in every local Kummer image. -/
theorem mem_selmer_iff_localKummer (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) (x : nativeH1 (WTorsion W n)) :
    x ∈ pointSelmerN F W n ↔ ∀ v : Place F,
      placeTorsionH1Map F v W n x ∈ Set.range (localPointKummerMap F v W n hn) := by
  change (∀ v : Place F, placePointH1Map F v W ((pointTorsionMap W n) x) = 0) ↔ _
  apply forall_congr'
  intro v
  have hc : placePointH1Map F v W ((pointTorsionMap W n) x) =
      nativeCoeffMap (repTorsionInclusion (absPointRep F v.Completion W) n)
        (placeTorsionH1Map F v W n x) := by
    exact congrArg (fun f : nativeH1 (WTorsion W n) ⟶
      nativeH1 (absPointRep F v.Completion W) => f x) (placeTorsionComm F v W n)
  rw [hc]
  exact localPointKummer_exact F v W n hn _

def pointShaN (W : WeierstrassCurve F) (n : ℕ) : AddSubgroup (pointSha F W) where
  carrier := {x | n • x = 0}
  zero_mem' := nsmul_zero _
  add_mem' := by
    intro x y hx hy
    change n • x = 0 at hx
    change n • y = 0 at hy
    change n • (x+y) = 0
    rw [nsmul_add,hx,hy,add_zero]
  neg_mem' := by
    intro x hx
    change n • x = 0 at hx
    change n • (-x) = 0
    rw [smul_neg,hx,neg_zero]

def selmerInjection (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    KummerQuotient W n →+ pointSelmerN F W n :=
  (pointKummerInjection W n hn).toAddMonoidHom.codRestrict _ (by
    intro P
    have hz := ((pointKummer_shortExact W n hn).2.1 _).2 ⟨P,rfl⟩
    have he : pointTorsionMap W n (pointKummerInjection W n hn P) = 0 :=
      congrArg Subtype.val hz
    change ∀ v : Place F, placePointH1Map F v W
      (pointTorsionMap W n (pointKummerInjection W n hn P)) = 0
    intro v
    rw [he,map_zero])

def selmerProjection (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    pointSelmerN F W n →+ pointShaN F W n := by
  let k := (pointKummerProjection W n hn).comp (pointSelmerN F W n).subtype
  let f : pointSelmerN F W n →+ pointSha F W :=
    ((KummerTarget W n).subtype.comp k).codRestrict _ (by intro z; exact z.prop)
  exact f.codRestrict _ (by intro z; exact Subtype.ext (k z).prop)

/-- The global Kummer maps give the finite-level Selmer–Sha short exact sequence. -/
theorem pointSelmer_shortExact (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (selmerInjection F W n hn) ∧
    Function.Exact (selmerInjection F W n hn) (selmerProjection F W n hn) ∧
    Function.Surjective (selmerProjection F W n hn) := by
  obtain ⟨hι,hE,hπ⟩ := pointKummer_shortExact W n hn
  refine ⟨fun P Q h => hι (congrArg Subtype.val h), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hx' : pointKummerProjection W n hn x.val = 0 :=
        Subtype.ext (congrArg (fun z : pointShaN F W n => z.val.val) hx)
      obtain ⟨P,hP⟩ := (hE x.val).1 hx'
      exact ⟨P,Subtype.ext hP⟩
    · rintro ⟨P,rfl⟩
      apply Subtype.ext
      apply Subtype.ext
      change pointTorsionMap W n (pointKummerInjection W n hn P) = 0
      exact congrArg (fun z : KummerTarget W n => z.val) ((hE _).2 ⟨P,rfl⟩)
  · intro y
    let y' : KummerTarget W n := ⟨y.val.val, congrArg Subtype.val y.prop⟩
    obtain ⟨x,hx⟩ := hπ y'
    have hx' : pointTorsionMap W n x = y.val.val := congrArg Subtype.val hx
    have hm : x ∈ pointSelmerN F W n := by
      change pointTorsionMap W n x ∈ pointSha F W
      rw [hx']
      exact y.val.prop
    exact ⟨⟨x,hm⟩,Subtype.ext (Subtype.ext hx')⟩

end SelmerPackage


end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
