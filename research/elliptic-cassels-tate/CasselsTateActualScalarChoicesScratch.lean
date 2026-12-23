import CasselsTateNativeScalarSubtractionScratch
import CasselsTateNativeResidualFamilyScratch
import CasselsNativeLineScalarNaturalityScratch
import CasselsCorrectedLineScalarDifferenceScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateActualScalarChoicesScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsGeometricLocalResidualScratch CasselsActualCompletionLineClassScratch
open CasselsTateNativeResidualFamilyScratch CasselsNativeLineScalarNaturalityScratch
open CasselsNativeScalarLocalizationScratch CasselsTateScalarChoiceInvarianceScratch
open CasselsGlobalBrauerReciprocityScratch CasselsCorrectedLineScalarDifferenceScratch
open CasselsRelativeBrauerSemilinearScratch CasselsDirectPadicBrauerLocalizationScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsRelativeLocalCharacterScratch
open CasselsCompletionScalarInflationScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsPadicRelativeModelInvariantScratch CasselsDirectFiniteBrauerInvariantScratch
open CasselsArchBrauerCanonicalEvaluationScratch CasselsRationalCircleTorsionScratch
open CasselsTwistedLineCochainScratch
open scoped BigOperators

attribute [local instance] completionAlg

open CasselsTateNativeScalarSubtractionScratch

section ModelRestriction

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (hKL : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift hKL)

private theorem normalize_finite_completion {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    pointedCompletionInvariant ι hKL
      (relativeLocalizationAt (Place.fin (finPlace L ι)) (Place.fin (finPlace K ι)) (completionsOver ι hKL) x) =
      finiteScalarInvariant ι hKL x := by
  letI := incAlg hKL
  letI := galoisRel hKL
  let h := completionsOver ι hKL
  letI := Place.mapAlgebra (inc hKL) h
  letI := iAlg ι hKL
  let F := localField K ι
  let T := localField L ι
  letI : CharZero F := Local.charZero p F
  letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  letI : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let I := finiteModelInvariant p F T (localField_monotone ι hKL) (pointed_isGalois ι hKL)
  let u := pointedRelativeH2Iso ι hKL
  let l := relativeLocalizationAt (Place.fin (finPlace L ι)) (Place.fin (finPlace K ι)) h
  have hP : directPadicLocalization ι hKL x = u.hom (l x) :=
    congrArg (fun f => f x) (directPadicLocalization_eq_completion ι hKL)
  exact congrArg I hP.symm

def nativeScalarRestriction (v : Place K) :
    letI := incAlg hKL
    letI := galoisRel hKL
    relativeH2 K L ⟶ NativeScalarAt hKL lift v :=
  letI := incAlg hKL
  letI := galoisRel hKL
  let w := nativeUpperPlace hKL lift v
  restrictScalarAt w

private theorem pointedNormalizer_restriction {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    pointedNormalizer hKL ι (restrictScalarAt (K := K) (Place.fin (finPlace L ι)) x) =
      finiteScalarInvariant ι hKL x := by
  letI := incAlg hKL
  letI := galoisRel hKL
  let w := Place.fin (finPlace L ι)
  let h := completionsOver ι hKL
  letI := Place.mapAlgebra (inc hKL) h
  let e := completionScalarTransport h
  let I := pointedCompletionInvariant ι hKL
  let C := restrictScalarAt (K := K) w
  change I (e.hom (C x)) = finiteScalarInvariant ι hKL x
  rw [transport_restrictScalarAt w h x]
  exact normalize_finite_completion hKL ι x

private theorem infiniteNormalizer_restriction (v : NumberField.InfinitePlace K)
    (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    infiniteNormalizer hKL lift v (restrictScalarAt (K := K) (Place.inf (lift v).val) x) =
      scalarInvariantFamily hKL lift x (Place.inf v) := by
  letI := incAlg hKL
  letI := galoisRel hKL
  let w := Place.inf (lift v).val
  let h := (lift v).prop
  letI := Place.mapAlgebra (inc hKL) h
  let e := completionScalarTransport h
  let I := (archRelativeInvariant h).toAdditive
  let C := restrictScalarAt (K := K) w
  change I (e.hom (C x)) = I (relativeLocalizationAt w (Place.inf v) h x)
  rw [transport_restrictScalarAt w h x]

private structure NativeAudit (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsGalois K L] where
  kit : NativePlaceKit K L
  scalar : relativeH2 K L → rationalModIntegers
  compat : ∀ x, kit.N (restrictScalarAt (K := K) kit.w x) = scalar x

private def verifiedNativeKitPointed {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    letI := incAlg hKL
    letI := galoisRel hKL
    NativeAudit K L :=
  letI := incAlg hKL
  letI := galoisRel hKL
  ⟨⟨Place.fin (finPlace L ι),pointedNormalizer hKL ι⟩,finiteScalarInvariant ι hKL,
    pointedNormalizer_restriction hKL ι⟩

private def verifiedNativeKitInfinite (v : NumberField.InfinitePlace K) :
    letI := incAlg hKL
    letI := galoisRel hKL
    NativeAudit K L :=
  letI := incAlg hKL
  letI := galoisRel hKL
  ⟨⟨Place.inf (lift v).val,infiniteNormalizer hKL lift v⟩,
    fun x => scalarInvariantFamily hKL lift x (Place.inf v),
    infiniteNormalizer_restriction hKL lift v⟩

private def verifiedNativeKit :
    letI := incAlg hKL
    letI := galoisRel hKL
    Place K → NativeAudit K L :=
  letI := incAlg hKL
  letI := galoisRel hKL
  fun v => match v with
  | .fin v => verifiedNativeKitPointed hKL (p := v.resPrime) (pointAt v)
  | .inf v => verifiedNativeKitInfinite hKL lift v

private theorem verifiedNativeKit_kit (v : Place K) :
    letI := incAlg hKL
    letI := galoisRel hKL
    (verifiedNativeKit hKL lift v).kit = nativePlaceKit hKL lift v := by
  cases v <;> rfl

private theorem verifiedNativeKit_scalar (v : Place K) (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    (verifiedNativeKit hKL lift v).scalar x = scalarInvariantFamily hKL lift x v := by
  cases v <;> rfl

theorem native_normalize_scalar_restriction (v : Place K) (x : letI := incAlg hKL; relativeH2 K L) :
    normalizeNative hKL lift v (nativeScalarRestriction hKL lift v x) =
    scalarInvariantFamily hKL lift x v := by
  letI := incAlg hKL
  letI := galoisRel hKL
  have H := (verifiedNativeKit hKL lift v).compat x
  rw [verifiedNativeKit_scalar,verifiedNativeKit_kit] at H
  exact H

private theorem nativeScalarRestriction_apply (v : Place K) (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    nativeScalarRestriction hKL lift v x =
      restrictScalarAt (K := K) (nativeUpperPlace hKL lift v) x := rfl

set_option maxHeartbeats 750000 in
private theorem native_family_sub_at
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (v : Place K)
    (r s : NativeScalarAt hKL lift v) (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    let w := nativeUpperPlace hKL lift v
    ∀ (a : PointCocycle W (MonoidHom.id Gal(L/K)))
      (f f' : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a)),
      IsResidualAt W a f w r →
      IsResidualAt W a f' w s →
      hasLocalTwistedPoint W a w →
      IsGlobalScalarDifference W a f f' x →
      s - r = nativeScalarRestriction hKL lift v x := by
  letI := incAlg hKL
  letI := galoisRel hKL
  intro w a f f' hr hs ha hx
  rw [nativeScalarRestriction_apply]
  exact @native_residual_sub K L inferInstance inferInstance inferInstance inferInstance
    (incAlg hKL) (galoisRel hKL) W inferInstance w a f f' r s hr hs ha x hx

/-- On one actual finite stage, changing the rational class by a
global scalar Brauer class cannot change the all-place value. -/
theorem actual_residual_sum_unchanged_by_scalar
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (r s : NativeScalarFamily hKL lift)
    (x : letI := incAlg hKL; relativeH2 K L) :
    letI := incAlg hKL
    letI := galoisRel hKL
    ∀ (a : PointCocycle W (MonoidHom.id Gal(L/K)))
      (f f' : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(L/K)) a)),
      IsGlobalScalarDifference W a f f' x →
      (∀ w : Place L, hasLocalTwistedPoint W a w) →
      IsResidualFamily hKL lift W a f r →
      IsResidualFamily hKL lift W a f' s →
      (∑ᶠ v : Place K, nativeValues hKL lift s v) =
        ∑ᶠ v : Place K, nativeValues hKL lift r v := by
  letI := incAlg hKL
  letI := galoisRel hKL
  intro a f f' hx ha hr hs
  have hfin := actual_residual_normalization_finite_support hKL lift W r a f hr
  have hloc : nativeValues hKL lift s = nativeValues hKL lift r + scalarInvariantFamily hKL lift x := by
    funext v
    let w := nativeUpperPlace hKL lift v
    let C := nativeScalarRestriction hKL lift v
    let M := normalizeNative hKL lift v
    have h₀ : s v - r v = C x :=
      native_family_sub_at hKL lift W v (r v) (s v) x a f f' (hr v) (hs v) (ha w) hx
    have hAdd : s v = r v + C x := (sub_eq_iff_eq_add.mp h₀).trans (add_comm _ _)
    have hNorm : M (C x) = scalarInvariantFamily hKL lift x v :=
      native_normalize_scalar_restriction hKL lift v x
    calc
      _ = M (r v + C x) := congrArg M hAdd
      _ = M (r v) + M (C x) := map_add M _ _
      _ = _ := congrArg (fun z => M (r v) + z) hNorm
  calc
    _ = ∑ᶠ v : Place K, (nativeValues hKL lift r v + scalarInvariantFamily hKL lift x v) :=
      congrArg (fun t : Place K → rationalModIntegers => ∑ᶠ v, t v) hloc
    _ = _ := (finsum_add_distrib hfin (scalarInvariantFamily_finite_support hKL lift x)).trans
      (by rw [scalarInvariantFamily_sum_zero,add_zero])

#print axioms native_residual_sub
#print axioms global_line_correction_scalar
#print axioms native_normalize_scalar_restriction
#print axioms actual_residual_sum_unchanged_by_scalar

end ModelRestriction

end CasselsTateActualScalarChoicesScratch
