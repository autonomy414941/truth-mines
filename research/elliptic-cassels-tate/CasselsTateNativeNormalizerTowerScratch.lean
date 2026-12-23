import CasselsTatePointedNormalizerTowerScratch
import CasselsArchChosenNormalizationScratch
import CasselsTateResidualTowerScratch
import CasselsTateStagePointTowerScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateNativeNormalizerTowerScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.Arith.Local
open CasselsTateNativeResidualFamilyScratch CasselsTateCoherentArchLiftScratch
open CasselsTateScalarTransportAtScratch CasselsRelativeLocalCharacterScratch
open CasselsRelativeBrauerSemilinearScratch CasselsPointedFiniteBrauerInvariantScratch CasselsPointedBrauerTowerScratch
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsGlobalBrauerReciprocityScratch
open CasselsPointedNativeTowerBridgeScratch CasselsCompletionScalarInflationScratch
open CasselsRationalCircleTorsionScratch
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateResidualTowerScratch CasselsTateNativeCompletionTowerScratch
open CasselsTateStagePointTowerScratch CasselsCorrectedLineCocycleScratch
open CasselsGeometricLocalResidualScratch CasselsTateGlobalLineInflationScratch

section Local

variable {K C T : Type} [Field K] [Field C] [Field T] [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {u : Place T} {w : Place C}

theorem residualAt_inflatedAt (hw : u.comap (algebraMap C T) = w)
    (a : PointCocycle W (MonoidHom.id Gal(C/K)))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(C/K)) a))
    (r : placeScalarSource (K := K) (w := w)) (hr : IsResidualAt W a f w r) :
    IsResidualAt W (extendPointCocycle (K := K) (C := C) (T := T) W a)
      (inflateLineCocycle (K := K) (C := C) (T := T) W a f) u
        (nativeTowerInflationAt (K := K) hw r) := by
  cases hw
  simpa only [nativeTowerInflationAt,eqToHom_refl,Category.id_comp]
    using residualAt_inflated (K := K) (C := C) (T := T) W u a f r hr


/-- Attach a prescribed scalar evaluation to the actual inflated
residue without comparing cohomology homomorphisms. -/
theorem exists_residualAt_inflated (hw : u.comap (algebraMap C T) = w)
    (a : PointCocycle W (MonoidHom.id Gal(C/K)))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(C/K)) a))
    (r : placeScalarSource (K := K) (w := w)) (hr : IsResidualAt W a f w r)
    (low : placeScalarSource (K := K) (w := w) → rationalModIntegers)
    (up : placeScalarSource (K := K) (w := u) → rationalModIntegers)
    (h : up (nativeTowerInflationAt (K := K) hw r) = low r) :
    ∃ s : placeScalarSource (K := K) (w := u),
      IsResidualAt W (extendPointCocycle (K := K) (C := C) (T := T) W a)
        (inflateLineCocycle (K := K) (C := C) (T := T) W a f) u s ∧ up s = low r :=
  ⟨nativeTowerInflationAt (K := K) hw r, residualAt_inflatedAt W hw a f r hr, h⟩

end Local

section Pointed

variable {K C T : IntermediateField ℚ ℂ}
variable [NumberField K] [NumberField C] [NumberField T]
variable [(GKrel K C).Normal] [(GKrel K T).Normal]
variable (j : K ≤ C) (k : C ≤ T)
local notation "l" => (j.trans k)

/-- Evaluate the already verified finite normalizer comparison on a
single class with an explicitly fixed source. -/
theorem finitePointedInvariant_apply {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (r : letI := incAlg j; letI := galoisRel j;
      placeScalarSource (K := K) (w := pointedPlace ι C)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    pointedNormalizer l ι (nativeTowerInflationAt (K := K) (completionsOver ι k) r) =
      pointedNormalizer j ι r := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  let V := placeScalarSource (K := K) (w := pointedPlace ι C)
  have h := CasselsTatePointedNormalizerTowerScratch.pointedNormalizer_inflation
      (K := K) (C := C) (T := T) j k ι
  exact congrArg (fun z : V →+ rationalModIntegers => z.toFun r) h

#print axioms finitePointedInvariant_apply

theorem coherentUpperPlace_comap (v : Place K) :
    (nativeUpperPlace l (coherentArchLift l) v).comap (inc k) =
      nativeUpperPlace j (coherentArchLift j) v := by
  cases v with
  | fin v => exact completionsOver (pointAt v) k
  | inf v => exact coherentArchLift_comap j k v

section ScalarBoundary

/-- Change only the name of a completion in its genuine scalar
cohomology class. This transports along an equality of places, not
an inferred equality of the completed cohomology presentations. -/
def scalarPlaceCast {B F : Type} [Field B] [Field F] [NumberField B] [NumberField F]
    [Algebra B F] [IsGalois B F] {w u : Place F} (h : w = u)
    (r : placeScalarSource (K := B) (w := w)) : placeScalarSource (K := B) (w := u) :=
  h ▸ r

theorem kitNorm_congr {B F : Type} [Field B] [Field F] [NumberField B] [NumberField F]
    [Algebra B F] [IsGalois B F] {low up : NativePlaceKit B F} (h : low = up)
    (r : placeScalarSource (K := B) (w := low.w)) :
    low.N r = up.N (scalarPlaceCast (B := B) (F := F) (congrArg NativePlaceKit.w h) r) := by
  cases h
  rfl

theorem nativeFinKit (u : FinPlace K) :
    letI := incAlg j
    letI := galoisRel j
    nativePlaceKit j (coherentArchLift j) (Place.fin u) =
      (⟨pointedPlace (pointAt u) C, pointedNormalizer j (pointAt u)⟩ : NativePlaceKit K C) := by
  rfl

/-- The equality of the canonical names of the two finite models. -/
theorem nativeFinName (u : FinPlace K) :
    nativeUpperPlace j (coherentArchLift j) (Place.fin u) = pointedPlace (pointAt u) C := by
  letI := incAlg j
  letI := galoisRel j
  exact congrArg NativePlaceKit.w (nativeFinKit j u)

theorem nativeInfName (u : NumberField.InfinitePlace K) :
    nativeUpperPlace j (coherentArchLift j) (Place.inf u) =
      Place.inf ((coherentArchLift j) u).val := by
  rfl

/-- Scalar inflation between the pointed finite completions. The
actual map is named once, before it is used by either invariant or
geometric residue calculations. -/
def finiteCanonicalMap {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    letI := incAlg j
    letI := incAlg l
    letI := galoisRel j
    letI := galoisRel l
    placeScalarSource (K := K) (w := pointedPlace ι C) →
      placeScalarSource (K := K) (w := pointedPlace ι T) := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  exact fun r => (nativeTowerInflationAt (K := K) (C := C) (T := T)
    (u := pointedPlace ι T) (w := pointedPlace ι C) (completionsOver ι k)).hom r

theorem finiteCanonicalMap_norm {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (r : letI := incAlg j; letI := galoisRel j;
      placeScalarSource (K := K) (w := pointedPlace ι C)) :
    pointedNormalizer l ι (finiteCanonicalMap j k ι r) = pointedNormalizer j ι r := by
  unfold finiteCanonicalMap
  exact finitePointedInvariant_apply (K := K) (C := C) (T := T) j k ι r

theorem finiteCanonicalMap_apply {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (r : letI := incAlg j; letI := galoisRel j;
      placeScalarSource (K := K) (w := pointedPlace ι C)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    finiteCanonicalMap j k ι r =
      (nativeTowerInflationAt (K := K) (C := C) (T := T)
        (u := pointedPlace ι T) (w := pointedPlace ι C) (completionsOver ι k)).hom r := by
  rfl

#print axioms finiteCanonicalMap_norm
#print axioms finiteCanonicalMap_apply

set_option maxHeartbeats 260000 in
/-- The scalar map at the chosen finite completion, with explicit
transport between the two names of each completion. -/
def finiteNativeTower (u : FinPlace K) :
    NativeScalarAt j (coherentArchLift j) (Place.fin u) →
      NativeScalarAt l (coherentArchLift l) (Place.fin u) := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  intro r
  let h₀ := nativeFinName j u
  let h₁ := nativeFinName l u
  let r₀ := scalarPlaceCast (B := K) (F := C) h₀ r
  let s := finiteCanonicalMap j k (pointAt u) r₀
  exact scalarPlaceCast (B := K) (F := T) h₁.symm s

/-- The ordinary scalar inflation along the coherent completion
places, retaining their existing names. -/
def directNativeTower (v : Place K) :=
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  nativeTowerInflationAt (K := K) (coherentUpperPlace_comap j k v)

set_option maxHeartbeats 260000 in
/-- The native scalar transport, explicitly identifying the chosen
completion names with their finite or infinite presentations. -/
def actualNativeTower (v : Place K) :
    NativeScalarAt j (coherentArchLift j) v → NativeScalarAt l (coherentArchLift l) v := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  cases v with
  | fin u => exact finiteNativeTower j k u
  | inf u => exact fun r => directNativeTower j k (Place.inf u) r

theorem actualNativeTower_inf_direct (u : NumberField.InfinitePlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.inf u)) :
    actualNativeTower j k (Place.inf u) r = directNativeTower j k (Place.inf u) r := by
  rfl

theorem scalarPlaceCast_cancel {B F : Type} [Field B] [Field F] [NumberField B] [NumberField F]
    [Algebra B F] [IsGalois B F] {w u : Place F} (h : w = u)
    (s : placeScalarSource (K := B) (w := u)) :
    scalarPlaceCast (B := B) (F := F) h (scalarPlaceCast (B := B) (F := F) h.symm s) = s := by
  cases h
  rfl

theorem normalizeFin_view (u : FinPlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.fin u)) :
    letI := incAlg j
    letI := galoisRel j
    normalizeNative j (coherentArchLift j) (Place.fin u) r =
      pointedNormalizer j (pointAt u) (scalarPlaceCast (B := K) (F := C) (nativeFinName j u) r) := by
  letI := incAlg j
  letI := galoisRel j
  exact kitNorm_congr (B := K) (F := C) (nativeFinKit j u) r

theorem normalizeInf_view (u : NumberField.InfinitePlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.inf u)) :
    letI := incAlg j
    letI := galoisRel j
    normalizeNative j (coherentArchLift j) (Place.inf u) r =
      infiniteNormalizer j (coherentArchLift j) u
        (scalarPlaceCast (B := K) (F := C) (nativeInfName j u) r) := by
  rfl

#print axioms normalizeFin_view
#print axioms normalizeInf_view

theorem actualNativeTower_fin (u : FinPlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.fin u)) :
    actualNativeTower j k (Place.fin u) r = finiteNativeTower j k u r := by
  rfl

theorem finiteNativeTower_asCast (u : FinPlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.fin u)) :
    letI := incAlg j
    letI := incAlg l
    letI := galoisRel j
    letI := galoisRel l
    finiteNativeTower j k u r =
      scalarPlaceCast (B := K) (F := T) (nativeFinName l u).symm
        (finiteCanonicalMap j k (pointAt u)
          (scalarPlaceCast (B := K) (F := C) (nativeFinName j u) r)) := by
  rfl

#print axioms finiteNativeTower_asCast

set_option maxHeartbeats 260000 in
theorem actualNativeTower_inf (u : NumberField.InfinitePlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.inf u)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    actualNativeTower j k (Place.inf u) r =
      scalarPlaceCast (B := K) (F := T) (nativeInfName l u).symm
        ((nativeTowerInflationAt (K := K) (C := C) (T := T)
          (u := Place.inf ((coherentArchLift l) u).val)
          (w := Place.inf ((coherentArchLift j) u).val)
          (coherentArchLift_comap j k u)).hom
            (scalarPlaceCast (B := K) (F := C) (nativeInfName j u) r)) := by
  rfl

#print axioms actualNativeTower_fin
#print axioms actualNativeTower_inf

#print axioms actualNativeTower

end ScalarBoundary

end Pointed

end CasselsTateNativeNormalizerTowerScratch
