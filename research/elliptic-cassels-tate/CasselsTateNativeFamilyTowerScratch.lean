import CasselsTateNativeNormalizerTowerScratch
import CasselsTateResidualTowerScratch
import CasselsTateActualValueScratch
import CasselsTateStagePointTowerScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateNativeFamilyTowerScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateNativeResidualFamilyScratch CasselsTateCoherentArchLiftScratch
open CasselsTateNativeNormalizerTowerScratch CasselsTateScalarTransportAtScratch CasselsPointedNativeTowerBridgeScratch
open CasselsTatePointedNormalizerTowerScratch CasselsArchChosenNormalizationScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsRelativeLocalCharacterScratch
open CasselsRelativeBrauerSemilinearScratch CasselsPointedBrauerTowerScratch
open CasselsGlobalBrauerReciprocityScratch CasselsPAdicAbsoluteBrauerExistenceScratch
open CasselsTateResidualTowerScratch CasselsTateNativeCompletionTowerScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsCompletionScalarInflationScratch
open CasselsTateInflatedLocalPointScratch CasselsLocalScalarFiniteDescentScratch
open CasselsTateStagePointTowerScratch
open CasselsGeometricLocalResidualScratch CasselsTateGlobalLineInflationScratch
open CasselsTateSameStagePairingScratch CasselsRationalCircleTorsionScratch
open CasselsCorrectedLineCocycleScratch CasselsTateActualValueScratch
open scoped Classical BigOperators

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


theorem residualAt_placeCast_iff {u w : Place C} (hw : w = u)
    (a : PointCocycle W (MonoidHom.id Gal(C/K)))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(C/K)) a))
    (r : placeScalarSource (K := K) (w := w)) :
    IsResidualAt W a f u (scalarPlaceCast (B := K) (F := C) hw r) ↔
      IsResidualAt W a f w r := by
  cases hw
  rfl

/-- Re-index an existing residue proof by an equality of places. -/
theorem residualAt_rename {u w : Place C}
    {a : PointCocycle W (MonoidHom.id Gal(C/K))}
    {f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(C/K)) a)}
    {r : placeScalarSource (K := K) (w := w)}
    (h : w = u) (hr : IsResidualAt W a f w r) :
    IsResidualAt W a f u (scalarPlaceCast (B := K) (F := C) h r) := by
  cases h
  exact hr

theorem residualAt_scalarEq
    (a : PointCocycle W (MonoidHom.id Gal(C/K)))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(C/K)) a))
    {s r : placeScalarSource (K := K) (w := w)}
    (h : s = r) (hr : IsResidualAt W a f w r) : IsResidualAt W a f w s :=
  Eq.mpr (congrArg (IsResidualAt W a f w) h) hr

end Local

section Family

variable {K C T : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField T]
variable [(GKrel K C).Normal] [(GKrel K T).Normal]
variable (j : K ≤ C) (k : C ≤ T)
local notation "l" => (j.trans k)

def inflateNativeFamily (r : NativeScalarFamily j (coherentArchLift j)) :
    NativeScalarFamily l (coherentArchLift l) :=
  fun v => actualNativeTower j k v (r v)

set_option maxHeartbeats 280000 in
theorem actualNativeTower_preserves_inv (v : Place K)
    (r : NativeScalarAt j (coherentArchLift j) v) :
    normalizeNative l (coherentArchLift l) v (actualNativeTower j k v r) =
      normalizeNative j (coherentArchLift j) v r := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  cases v with
  | fin u =>
    rw [normalizeFin_view l u, normalizeFin_view j u, actualNativeTower_fin j k u,
      finiteNativeTower_asCast j k u, scalarPlaceCast_cancel]
    exact finiteCanonicalMap_norm (K := K) (C := C) (T := T) j k (pointAt u)
      (scalarPlaceCast (B := K) (F := C) (nativeFinName j u) r)
  | inf u =>
    rw [normalizeInf_view l u, normalizeInf_view j u, actualNativeTower_inf j k u,
      scalarPlaceCast_cancel]
    exact infiniteNormalizer_inflation (K := K) (C := C) (T := T) j k u
      (scalarPlaceCast (B := K) (F := C) (nativeInfName j u) r)

#print axioms actualNativeTower_preserves_inv

theorem lineSum_inflation (r : NativeScalarFamily j (coherentArchLift j)) :
    lineSum l (coherentArchLift l) (inflateNativeFamily j k r) =
      lineSum j (coherentArchLift j) r := by
  letI := incAlg j
  letI := incAlg l
  letI := galoisRel j
  letI := galoisRel l
  have h : nativeValues l (coherentArchLift l) (inflateNativeFamily j k r) =
      nativeValues j (coherentArchLift j) r := by
    funext v
    exact actualNativeTower_preserves_inv j k v (r v)
  exact congrArg (fun f : Place K → rationalModIntegers => ∑ᶠ v : Place K, f v) h

variable (W : WeierstrassCurve K) [W.IsElliptic]

section DirectNativeResidueProof

attribute [local irreducible] IsResidualAt

set_option maxHeartbeats 210000 in
def NamedDirectResidue (v : Place K) : Prop :=
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    ∀ (a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)))
      (f : cocycles₂ (twistUnitRep W.toAffine (MonoidHom.id Gal(C/K)) a))
      (r : NativeScalarAt j (coherentArchLift j) v),
      IsResidualAt W.toAffine a f (nativeUpperPlace j (coherentArchLift j) v) r →
      ∀ (s : NativeScalarAt l (coherentArchLift l) v),
        s = directNativeTower j k v r →
        IsResidualAt W.toAffine (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a)
          (inflateLineCocycle (K := K) (C := C) (T := T) W.toAffine a f)
          (nativeUpperPlace l (coherentArchLift l) v) s

set_option maxHeartbeats 230000 in
theorem namedDirectResidue (v : Place K) : NamedDirectResidue j k W v := by
  unfold NamedDirectResidue
  intro a f r hr s hs
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  let u := nativeUpperPlace l (coherentArchLift l) v
  let w := nativeUpperPlace j (coherentArchLift j) v
  let g := extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a
  let f' := inflateLineCocycle (K := K) (C := C) (T := T) W.toAffine a f
  have htop := residualAt_inflatedAt (K := K) (C := C) (T := T) (u := u) (w := w)
    W.toAffine (coherentUpperPlace_comap j k v) a f r hr
  dsimp only [directNativeTower] at hs
  exact residualAt_scalarEq (K := K) (C := T) (w := u) W.toAffine g f' hs htop

#print axioms namedDirectResidue

end DirectNativeResidueProof

set_option maxHeartbeats 480000 in
theorem actualNativeTower_residue (v : Place K) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    ∀ (a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)))
      (f : cocycles₂ (twistUnitRep W.toAffine (MonoidHom.id Gal(C/K)) a))
      (r : NativeScalarAt j (coherentArchLift j) v),
      IsResidualAt W.toAffine a f (nativeUpperPlace j (coherentArchLift j) v) r →
        IsResidualAt W.toAffine (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a)
          (inflateLineCocycle (K := K) (C := C) (T := T) W.toAffine a f)
          (nativeUpperPlace l (coherentArchLift l) v) (actualNativeTower j k v r) := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  intro a f r hr
  let g := extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a
  let f' := inflateLineCocycle (K := K) (C := C) (T := T) W.toAffine a f
  cases v with
  | fin u =>
    let r₀ := scalarPlaceCast (B := K) (F := C) (nativeFinName j u) r
    have hr₀ := (residualAt_placeCast_iff W.toAffine (nativeFinName j u) a f r).2 hr
    have htop := residualAt_inflatedAt (K := K) (C := C) (T := T)
      (u := pointedPlace (pointAt u) T) (w := pointedPlace (pointAt u) C)
      W.toAffine (completionsOver (pointAt u) k) a f r₀ hr₀
    rw [← finiteCanonicalMap_apply (K := K) (C := C) (T := T) j k (pointAt u) r₀] at htop
    have h := (residualAt_placeCast_iff (K := K) (C := T) W.toAffine
      (nativeFinName l u).symm g f' (finiteCanonicalMap j k (pointAt u) r₀)).2 htop
    rw [← finiteNativeTower_asCast j k u r, ← actualNativeTower_fin j k u r] at h
    exact h
  | inf u =>
    have hArch := namedDirectResidue j k W (Place.inf u)
    unfold NamedDirectResidue at hArch
    have h := hArch a f r hr (actualNativeTower j k (Place.inf u) r)
      (actualNativeTower_inf_direct j k u r)
    exact h

#print axioms actualNativeTower_residue

set_option maxHeartbeats 310000 in
/-- Computing the classical value at a larger true finite Galois
stage preserves the sum and supplies its actual residual family. -/
theorem IsLineValue_inflated (v : rationalModIntegers) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    ∀ (a b : PointCocycle W.toAffine (MonoidHom.id Gal(C/K))),
      IsLineValue W j v a b →
      IsLineValue W l v (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a)
        (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine b) := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  intro a b h
  obtain ⟨f,t,r,hf,hr,hs⟩ := h
  let F := inflateLineCocycle (K := K) (C := C) (T := T) W.toAffine a f
  let U := inflateScalarPrimitive (K := K) (C := C) (T := T) t
  let R := inflateNativeFamily j k r
  have hF := correctedLine_inflation (K := K) (C := C) (T := T) W.toAffine a b f t hf
  have hR : IsResidualFamily l (coherentArchLift l) W.toAffine
      (extendPointCocycle (K := K) (C := C) (T := T) W.toAffine a) F R := by
    intro v
    exact actualNativeTower_residue j k W v a f (r v) (hr v)
  exact ⟨F,U,R,hF,hR,(lineSum_inflation j k r).trans hs⟩

#print axioms lineSum_inflation
#print axioms IsLineValue_inflated

end Family

end CasselsTateNativeFamilyTowerScratch
