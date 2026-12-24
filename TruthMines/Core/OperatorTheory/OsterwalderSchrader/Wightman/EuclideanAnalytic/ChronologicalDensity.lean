module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteDensity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ComplexGerms
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic

open AbsoluteNormalization RotatedCut ForwardAtlas ComplexGerms RelativeCoordinates

private theorem canonical_test_collisionFlat {n : ℕ} (f : 𝓢(Eucl (n*4),ℂ))
    (hf : tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n) :
    CollisionFlat (affinePull (canonicalAbsoluteCoords n) 0 f) := by
  apply collisionFlat_of_chronological_support
  rw [affinePull_tsupport]
  intro x hx
  have he : canonicalAbsoluteCoords n x ∈ tsupport (f : Eucl (n*4) → ℂ) := by
    simpa only [mem_preimage,add_zero] using hx
  have h := hf he
  change strictChronological ((canonicalAbsoluteCoords n).symm (canonicalAbsoluteCoords n x)) at h
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

def absoluteDisplacement (n : ℕ) (a : Euclidean4) : Eucl (n*4) :=
  canonicalAbsoluteCoords n (fun _ => a)

private theorem canonical_translate {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (a : Euclidean4) (f : 𝓢(Eucl (n*4),ℂ))
    (hf : tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n) :
    canonicalAbsoluteDistribution F n f =
      canonicalAbsoluteDistribution F n (affinePull (ContinuousLinearEquiv.refl ℝ _) (-absoluteDisplacement n a) f) := by
  let Q := canonicalAbsoluteCoords n
  let shift := affinePull (ContinuousLinearEquiv.refl ℝ (Eucl (n*4))) (-absoluteDisplacement n a) f
  have he : affinePull Q 0 shift = translationTest n (-a) (affinePull Q 0 f) := by
    ext y
    simp only [shift,affinePull_apply,translationTest_apply,ContinuousLinearEquiv.refl_apply,add_zero]
    congr 1
  change F n _ (affinePull Q 0 f) = F n _ (affinePull Q 0 shift)
  rw [he]
  exact h.translations n (fun _ => PUnit.unit) _ (canonical_test_collisionFlat f hf) (-a)

private theorem canonicalChronological_coords_add {n : ℕ} (x : Tuples n)
    (hx : StrictMono (fun i => x i 0)) (a : Euclidean4) :
    canonicalAbsoluteCoords n x + absoluteDisplacement n a ∈ canonicalChronological n := by
  change (canonicalAbsoluteCoords n).symm
    (canonicalAbsoluteCoords n x + canonicalAbsoluteCoords n (fun _ => a)) ∈
      {z | strictChronological z}
  rw [← map_add,ContinuousLinearEquiv.symm_apply_apply]
  intro i j hij
  have hi := hx hij
  change x i 0+a 0 < x j 0+a 0
  linarith

private theorem chronological_add {n : ℕ} {x : Eucl (n*4)}
    (hx : x∈canonicalChronological n) (a : Euclidean4) :
    x+absoluteDisplacement n a ∈ canonicalChronological n := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    canonicalChronological_coords_add ((canonicalAbsoluteCoords n).symm x) hx a

private theorem affinePull_compact {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) (a : E)
    (f : 𝓢(E,ℂ)) (hf : HasCompactSupport (f : E → ℂ)) :
    HasCompactSupport (affinePull L a f : G → ℂ) := by
  change IsCompact (tsupport (affinePull L a f : G → ℂ))
  rw [affinePull_tsupport]
  let e : G ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight a)
  change IsCompact (e ⁻¹' tsupport (f : E → ℂ))
  exact e.isCompact_preimage.mpr hf

/-- One real analytic chronological density of an ambient representative,
with actual testing on every compact Schwartz function in the chamber. -/
theorem canonical_OS_all_compact_density {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (n : ℕ) :
    ∃ g : Eucl (n*4) → ℂ, AnalyticOnNhd ℝ g (canonicalChronological n) ∧
      ∀ f : 𝓢(Eucl (n*4),ℂ), HasCompactSupport (f : Eucl (n*4) → ℂ) →
        tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n →
        canonicalAbsoluteDistribution F n f = ∫ y, g y * f y := by
  cases n with
  | zero =>
    refine ⟨fun _ => 1,analyticOnNhd_const,?_⟩
    intro f _ _
    change F 0 (fun _ => PUnit.unit) (affinePull (canonicalAbsoluteCoords 0) 0 f) = _
    rw [h.normalized, affinePull_apply,map_zero,zero_add]
    simp [volume_euclideanSpace_eq_dirac]
  | succ n =>
    obtain ⟨g,hg,hl⟩ := canonical_OS_analytic_chamber h (Nat.succ_pos n)
    exact ⟨g,hg,fun f hc hs => compact_representation_of_local
      (canonicalChronological_isOpen (n+1)) (canonicalAbsoluteDistribution F (n+1)) g
      hg.continuousOn hl f hc hs⟩

/-- The representation determines one density restriction, independent
of the chosen compact partition, analytic representatives or extension. -/
theorem canonical_OS_density_unique {F : ScalarFamily} {n : ℕ}
    {g k : Eucl (n*4) → ℂ} (hg : ContinuousOn g (canonicalChronological n))
    (hk : ContinuousOn k (canonicalChronological n))
    (hG : ∀ f : 𝓢(Eucl (n*4),ℂ), HasCompactSupport (f : Eucl (n*4) → ℂ) →
      tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y)
    (hK : ∀ f : 𝓢(Eucl (n*4),ℂ), HasCompactSupport (f : Eucl (n*4) → ℂ) →
      tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n →
      canonicalAbsoluteDistribution F n f = ∫ y, k y*f y) :
    EqOn g k (canonicalChronological n) :=
  continuous_representatives_eqOn (canonicalChronological_isOpen n) hg hk
    (fun f hc hs => (hG f hc hs).symm.trans (hK f hc hs))

/-- Translation invariance of the actual density follows from E1 on the
collision-flat test and translation invariance of its actual Haar measure. -/
theorem canonical_OS_density_translation {F : ScalarFamily} (h : ScalarOSAnalyticInput F) {n : ℕ}
    {g : Eucl (n*4) → ℂ} (hg : ContinuousOn g (canonicalChronological n))
    (hG : ∀ f : 𝓢(Eucl (n*4),ℂ), HasCompactSupport (f : Eucl (n*4) → ℂ) →
      tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y)
    (a : Euclidean4) :
    EqOn g (fun x => g (x+absoluteDisplacement n a)) (canonicalChronological n) := by
  let O := canonicalChronological n
  let d := absoluteDisplacement n a
  let L (x : Eucl (n*4)) := x+d
  have hL : Continuous L := continuous_id.add continuous_const
  have hLO : MapsTo L O O := fun x hx => chronological_add hx a
  apply canonical_OS_density_unique hg (hg.comp hL.continuousOn hLO) hG
  intro f hc hs
  let f' := affinePull (ContinuousLinearEquiv.refl ℝ (Eucl (n*4))) (-d) f
  have hc' : HasCompactSupport (f' : Eucl (n*4) → ℂ) :=
    affinePull_compact _ _ _ hc
  have hs' : tsupport (f' : Eucl (n*4) → ℂ) ⊆ O := by
    change tsupport (affinePull (ContinuousLinearEquiv.refl ℝ _) (-d) f : Eucl (n*4) → ℂ) ⊆ O
    rw [affinePull_tsupport]
    intro y hy
    have hP : y-d ∈ tsupport (f : Eucl (n*4) → ℂ) := by
      simpa only [ContinuousLinearEquiv.refl_apply,mem_preimage,sub_eq_add_neg] using hy
    have hM : (y-d)+d ∈ O := chronological_add (hs hP) a
    rwa [sub_add_cancel] at hM
  calc
    _ = canonicalAbsoluteDistribution F n f' := canonical_translate h a f hs
    _ = ∫ y, g y*f' y := hG f' hc' hs'
    _ = ∫ y, g (y+d)*f' (y+d) :=
      (integral_add_right_eq_self (fun y => g y*f' y) d).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [f',affinePull_apply,ContinuousLinearEquiv.refl_apply,add_neg_cancel_right,Function.comp_apply,L]

/-- Exact actual tuple volume, not a chosen coordinate-only density. -/
theorem canonical_OS_density_absolute_test {F : ScalarFamily} {n : ℕ}
    {g : Eucl (n*4) → ℂ}
    (hG : ∀ f : 𝓢(Eucl (n*4),ℂ), HasCompactSupport (f : Eucl (n*4) → ℂ) →
      tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y)
    (f : Test n) (hc : HasCompactSupport (f : Tuples n → ℂ))
    (hs : tsupport (f : Tuples n → ℂ) ⊆ {x | strictChronological x}) :
    F n (fun _ => PUnit.unit) f =
      ∫ x : Tuples n, g (canonicalAbsoluteCoords n x)*f x := by
  let Q := canonicalAbsoluteCoords n
  let a := affinePull Q.symm 0 f
  have hc' : HasCompactSupport (a : Eucl (n*4) → ℂ) := affinePull_compact _ _ _ hc
  have hs' : tsupport (a : Eucl (n*4) → ℂ) ⊆ canonicalChronological n := by
    change tsupport (affinePull Q.symm 0 f : Eucl (n*4) → ℂ) ⊆ _
    rw [affinePull_tsupport]
    intro x hx
    exact hs (by simpa only [mem_preimage,add_zero] using hx)
  have he : affinePull Q 0 a = f := by
    ext x
    simp only [a,affinePull_apply,add_zero,ContinuousLinearEquiv.symm_apply_apply]
  have hQ : MeasurePreserving Q := canonicalCoords_measurePreserving n
  have hInt := hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => g y*a y)
  calc
    _ = canonicalAbsoluteDistribution F n a := by
      change F n _ f = F n _ (affinePull Q 0 a)
      rw [he]
    _ = ∫ y, g y*a y := hG a hc' hs'
    _ = ∫ x : Tuples n, g (Q x)*a (Q x) := hInt.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [a,affinePull_apply,add_zero,ContinuousLinearEquiv.symm_apply_apply]
      rfl

/-- The actual positive Euclidean difference-variable lift. The sign is
opposite to the temporal momentum read convention in the boundary theorem. -/
def relativeCoordLift (k : ℕ) : Eucl (k*4) →L[ℝ] Eucl ((k+1)*4) :=
  (canonicalAbsoluteCoords (k+1)).toContinuousLinearMap.comp
    ((positiveAbsoluteLift k).toContinuousLinearMap.comp
      (canonicalAbsoluteCoords k).symm.toContinuousLinearMap)

def relativeChronological (k : ℕ) : Set (Eucl (k*4)) :=
  relativeCoordLift k ⁻¹' canonicalChronological (k+1)

theorem relativeChronological_isOpen (k : ℕ) : IsOpen (relativeChronological k) :=
  (canonicalChronological_isOpen (k+1)).preimage (relativeCoordLift k).continuous

theorem relativeChronological_iff {k : ℕ} (x : Eucl (k*4)) :
    x ∈ relativeChronological k ↔ ∀ i, 0 < (canonicalAbsoluteCoords k).symm x i 0 := by
  change strictChronological ((canonicalAbsoluteCoords (k+1)).symm
    ((canonicalAbsoluteCoords (k+1)) (positiveAbsoluteLift k ((canonicalAbsoluteCoords k).symm x)))) ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · intro h i
    have hlt := h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have he := congrArg (fun p : Euclidean4 => p 0)
      (positiveAbsoluteLift_succ ((canonicalAbsoluteCoords k).symm x) i)
    change positiveAbsoluteLift k ((canonicalAbsoluteCoords k).symm x) i.succ 0 -
      positiveAbsoluteLift k ((canonicalAbsoluteCoords k).symm x) i.castSucc 0 =
      (canonicalAbsoluteCoords k).symm x i 0 at he
    linarith
  · exact positiveAbsoluteLift_strict _

def relativeDensity {k : ℕ} (g : Eucl ((k+1)*4) → ℂ) : Eucl (k*4) → ℂ :=
  g ∘ relativeCoordLift k

theorem relativeDensity_analytic {k : ℕ} {g : Eucl ((k+1)*4) → ℂ}
    (hg : AnalyticOnNhd ℝ g (canonicalChronological (k+1))) :
    AnalyticOnNhd ℝ (relativeDensity g) (relativeChronological k) := by
  intro y hy
  exact (hg _ hy).comp ((relativeCoordLift k).analyticAt y)

/-- The unique absolute density depends on the actual adjacent time
and spatial differences, not on the first Euclidean spacetime point. -/
theorem canonical_density_relative {F : ScalarFamily} (h : ScalarOSAnalyticInput F) {k : ℕ}
    {g : Eucl ((k+1)*4) → ℂ} (hg : ContinuousOn g (canonicalChronological (k+1)))
    (hG : ∀ f : 𝓢(Eucl ((k+1)*4),ℂ), HasCompactSupport (f : Eucl ((k+1)*4) → ℂ) →
      tsupport (f : Eucl ((k+1)*4) → ℂ) ⊆ canonicalChronological (k+1) →
      canonicalAbsoluteDistribution F (k+1) f = ∫ y, g y*f y)
    {X : Tuples (k+1)} (hX : strictChronological X) :
    g (canonicalAbsoluteCoords (k+1) X) =
      relativeDensity g (canonicalAbsoluteCoords k
        (relativeIncrement (fun i => (timeGaps X i).re) (spaceGaps X))) := by
  let Q := canonicalAbsoluteCoords (k+1)
  have hx : Q X ∈ canonicalChronological (k+1) := by
    change strictChronological (Q.symm (Q X))
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have ht := canonical_OS_density_translation h hg hG (-X 0) hx
  change g (Q X) = g (Q X + Q (fun _ => -X 0)) at ht
  rw [← map_add] at ht
  change g (Q X) = g (Q (fun i => X i-X 0)) at ht
  rw [← gapIncrement_time_space X]
  change g (Q X) = g (Q (positiveAbsoluteLift k
    ((canonicalAbsoluteCoords k).symm (canonicalAbsoluteCoords k (gapIncrement X)))))
  rw [ContinuousLinearEquiv.symm_apply_apply, positiveAbsoluteLift_gapIncrement]
  exact ht

def relativeCoordRead (k : ℕ) (x : Eucl ((k+1)*4)) : Eucl (k*4) :=
  canonicalAbsoluteCoords k (gapIncrement ((canonicalAbsoluteCoords (k+1)).symm x))

theorem relativeCoordRead_continuous (k : ℕ) : Continuous (relativeCoordRead k) := by
  apply (canonicalAbsoluteCoords k).continuous.comp
  apply continuous_pi
  intro i
  exact ((continuous_apply i.succ).comp (canonicalAbsoluteCoords (k+1)).symm.continuous).sub
    ((continuous_apply i.castSucc).comp (canonicalAbsoluteCoords (k+1)).symm.continuous)

theorem relativeCoordRead_lift {k : ℕ} (x : Eucl (k*4)) :
    relativeCoordRead k (relativeCoordLift k x) = x := by
  change canonicalAbsoluteCoords k (gapIncrement ((canonicalAbsoluteCoords (k+1)).symm
    ((canonicalAbsoluteCoords (k+1)) (positiveAbsoluteLift k ((canonicalAbsoluteCoords k).symm x))))) = x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have he : gapIncrement (positiveAbsoluteLift k ((canonicalAbsoluteCoords k).symm x)) =
      (canonicalAbsoluteCoords k).symm x := by
    funext i
    exact positiveAbsoluteLift_succ _ i
  rw [he,ContinuousLinearEquiv.apply_symm_apply]

theorem relativeCoordRead_chronological (k : ℕ) :
    MapsTo (relativeCoordRead k) (canonicalChronological (k+1)) (relativeChronological k) := by
  intro x hx
  apply (relativeChronological_iff _).mpr
  intro i
  let X := (canonicalAbsoluteCoords (k+1)).symm x
  change 0 < ((canonicalAbsoluteCoords k).symm (canonicalAbsoluteCoords k (gapIncrement X))) i 0
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change 0 < X i.succ 0-X i.castSucc 0
  exact sub_pos.mpr ((show strictChronological X from hx) (show i.castSucc < i.succ from Fin.castSucc_lt_succ))

/-- A test representation in actual tuple volume also gives the
canonical coordinate representation, with exactly the same density. -/
private theorem absolute_test_to_canonical {F : ScalarFamily} {n : ℕ}
    {g : Eucl (n*4) → ℂ}
    (hG : ∀ f : Test n, HasCompactSupport (f : Tuples n → ℂ) →
      tsupport (f : Tuples n → ℂ) ⊆ {x | strictChronological x} →
      F n (fun _ => PUnit.unit) f = ∫ x : Tuples n, g (canonicalAbsoluteCoords n x)*f x)
    (f : 𝓢(Eucl (n*4),ℂ)) (hc : HasCompactSupport (f : Eucl (n*4) → ℂ))
    (hs : tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n) :
    canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  let Q := canonicalAbsoluteCoords n
  let a := affinePull Q 0 f
  have hc' : HasCompactSupport (a : Tuples n → ℂ) := affinePull_compact _ _ _ hc
  have hs' : tsupport (a : Tuples n → ℂ) ⊆ {x | strictChronological x} := by
    change tsupport (affinePull Q 0 f : Tuples n → ℂ) ⊆ _
    rw [affinePull_tsupport]
    intro x hx
    have h := hs (by simpa only [mem_preimage,add_zero] using hx)
    change strictChronological (Q.symm (Q x)) at h
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hQ : MeasurePreserving Q := canonicalCoords_measurePreserving n
  have he := hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => g y*f y)
  calc
    _ = ∫ x : Tuples n, g (Q x)*a x := hG a hc' hs'
    _ = ∫ x : Tuples n, g (Q x)*f (Q x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [a,affinePull_apply,add_zero]
    _ = _ := he

/-- Uniqueness of the relative chronological function already follows
from its tested values on the original compact joint Schwartz tests. -/
theorem relative_density_unique {F : ScalarFamily} {k : ℕ} {g h : Eucl (k*4) → ℂ}
    (hg : ContinuousOn g (relativeChronological k)) (hh : ContinuousOn h (relativeChronological k))
    (hG : ∀ f : Test (k+1), HasCompactSupport (f : Tuples (k+1) → ℂ) →
      tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x} →
      F (k+1) (fun _ => PUnit.unit) f = ∫ x : Tuples (k+1),
        g (canonicalAbsoluteCoords k (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x)
    (hH : ∀ f : Test (k+1), HasCompactSupport (f : Tuples (k+1) → ℂ) →
      tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x} →
      F (k+1) (fun _ => PUnit.unit) f = ∫ x : Tuples (k+1),
        h (canonicalAbsoluteCoords k (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x) :
    EqOn g h (relativeChronological k) := by
  let R := relativeCoordRead k
  have hR : ∀ X : Tuples (k+1), R (canonicalAbsoluteCoords (k+1) X) =
      canonicalAbsoluteCoords k (relativeIncrement (fun i => (timeGaps X i).re) (spaceGaps X)) := by
    intro X
    change canonicalAbsoluteCoords k (gapIncrement ((canonicalAbsoluteCoords (k+1)).symm
      ((canonicalAbsoluteCoords (k+1)) X))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,gapIncrement_time_space]
  have hrep (q : Eucl (k*4) → ℂ)
      (hq : ∀ f : Test (k+1), HasCompactSupport (f : Tuples (k+1) → ℂ) →
        tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x} →
        F (k+1) (fun _ => PUnit.unit) f = ∫ x : Tuples (k+1),
          q (canonicalAbsoluteCoords k (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x) :
      ∀ f : 𝓢(Eucl ((k+1)*4),ℂ), HasCompactSupport (f : Eucl ((k+1)*4) → ℂ) →
        tsupport (f : Eucl ((k+1)*4) → ℂ) ⊆ canonicalChronological (k+1) →
        canonicalAbsoluteDistribution F (k+1) f = ∫ y, (q ∘ R) y * f y := by
    apply absolute_test_to_canonical
    intro f hc hs
    rw [hq f hc hs]
    apply integral_congr_ae
    filter_upwards [] with X
    rw [Function.comp_apply,hR]
  have hcont (q : Eucl (k*4) → ℂ) (hq : ContinuousOn q (relativeChronological k)) :
      ContinuousOn (q ∘ R) (canonicalChronological (k+1)) :=
    hq.comp (relativeCoordRead_continuous k).continuousOn (relativeCoordRead_chronological k)
  have he := canonical_OS_density_unique (hcont g hg) (hcont h hh) (hrep g hG) (hrep h hH)
  intro x hx
  have he' := he (show relativeCoordLift k x ∈ canonicalChronological (k+1) from hx)
  simpa only [Function.comp_apply,R,relativeCoordRead_lift] using he'

/-- A0 of OS II, section V.1: a genuine joint real-analytic relative
Euclidean function, holomorphic in a complex neighborhood of the entire
strictly chronological relative domain. All compact joint Schwartz
tests on that domain recover the original corrected distribution. -/
theorem corrected_OS_A0 {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (k : ℕ) :
    ∃ (g : Eucl (k*4) → ℂ) (V : Set (ComplexCoords (k*4))) (G : ComplexCoords (k*4) → ℂ),
      (∀ x, x ∈ relativeChronological k ↔ ∀ i, 0 < (canonicalAbsoluteCoords k).symm x i 0) ∧
      AnalyticOnNhd ℝ g (relativeChronological k) ∧ IsOpen V ∧
      embedReal '' relativeChronological k ⊆ V ∧
      AnalyticOnNhd ℂ G V ∧ (∀ x∈relativeChronological k, G (embedReal x)=g x) ∧
      (∀ (W : Set (ComplexCoords (k*4))) (H : ComplexCoords (k*4) → ℂ),
        IsOpen W → embedReal '' relativeChronological k ⊆ W → AnalyticOnNhd ℂ H W →
        (∀ x∈relativeChronological k, H (embedReal x)=g x) →
        ∀ x∈relativeChronological k, G =ᶠ[𝓝 (embedReal x)] H) ∧
      ∀ (f : Test (k+1)), HasCompactSupport (f : Tuples (k+1) → ℂ) →
        tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x} →
        F (k+1) (fun _ => PUnit.unit) f =
          ∫ x : Tuples (k+1), g (canonicalAbsoluteCoords k
            (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x := by
  obtain ⟨a,ha,hA⟩ := canonical_OS_all_compact_density h (k+1)
  let g := relativeDensity a
  have hg : AnalyticOnNhd ℝ g (relativeChronological k) := relativeDensity_analytic ha
  obtain ⟨V,hV,hsub,G,hG,hagree⟩ := real_analytic_complex_neighborhood hg
  refine ⟨g,V,G,relativeChronological_iff,hg,hV,hsub,hG,hagree,?_,?_⟩
  · intro W H hW hWsub hH hHagree x hx
    exact complex_extension_germ_unique (relativeChronological_isOpen k) hV hW hsub hWsub hG hH
      (fun y hy => (hagree y hy).trans (hHagree y hy).symm) hx
  intro f hc hs
  rw [canonical_OS_density_absolute_test hA f hc hs]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x∈tsupport (f : Tuples (k+1) → ℂ)
  · rw [canonical_density_relative h ha.continuousOn hA (hs hx)]
  · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- Primitive corrected scalar OS data, no ambient extension or prior
analyticity assumed, yields the actual OS II A0 chronological function.
The complex germ is unique for its real restriction. The global growth
and full joint time tube are subsequent statements. -/
theorem primitive_OS_A0 {S : FlatScalarFamily} (h : FlatScalarOSAnalyticInput S) (k : ℕ) :
    ∃ (g : Eucl (k*4) → ℂ) (V : Set (ComplexCoords (k*4))) (G : ComplexCoords (k*4) → ℂ),
      (∀ x, x ∈ relativeChronological k ↔ ∀ i, 0 < (canonicalAbsoluteCoords k).symm x i 0) ∧
      AnalyticOnNhd ℝ g (relativeChronological k) ∧ IsOpen V ∧
      embedReal '' relativeChronological k ⊆ V ∧
      AnalyticOnNhd ℂ G V ∧ (∀ x∈relativeChronological k, G (embedReal x)=g x) ∧
      (∀ (W : Set (ComplexCoords (k*4))) (H : ComplexCoords (k*4) → ℂ),
        IsOpen W → embedReal '' relativeChronological k ⊆ W → AnalyticOnNhd ℂ H W →
        (∀ x∈relativeChronological k, H (embedReal x)=g x) →
        ∀ x∈relativeChronological k, G =ᶠ[𝓝 (embedReal x)] H) ∧
      ∀ (f : Test (k+1)), HasCompactSupport (f : Tuples (k+1) → ℂ) →
        ∀ hs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x},
        S (k+1) ⟨f,collisionFlat_of_chronological_support f hs⟩ =
          ∫ x : Tuples (k+1), g (canonicalAbsoluteCoords k
            (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x := by
  obtain ⟨F,hF,hOS⟩ := h.exists_tempered_extension
  obtain ⟨g,V,G,hdom,hg,hV,hsub,hG,hagree,huniq,hrepr⟩ := corrected_OS_A0 hOS k
  refine ⟨g,V,G,hdom,hg,hV,hsub,hG,hagree,huniq,?_⟩
  intro f hc hs
  rw [← hF (k+1) (fun _ => PUnit.unit) ⟨f,collisionFlat_of_chronological_support f hs⟩]
  exact hrepr f hc hs

/-- The primitive data determine the real relative density uniquely.
This comparison does not depend on which ambient tempered extension
Hahn–Banach produced. -/
theorem primitive_OS_A0_unique {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) {k : ℕ}
    {g h : Eucl (k*4) → ℂ}
    (hg : ContinuousOn g (relativeChronological k)) (hh : ContinuousOn h (relativeChronological k))
    (hG : ∀ (f : Test (k+1)), HasCompactSupport (f : Tuples (k+1) → ℂ) →
        ∀ hs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x},
        S (k+1) ⟨f,collisionFlat_of_chronological_support f hs⟩ =
          ∫ x : Tuples (k+1), g (canonicalAbsoluteCoords k
            (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x)
    (hH : ∀ (f : Test (k+1)), HasCompactSupport (f : Tuples (k+1) → ℂ) →
        ∀ hs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x},
        S (k+1) ⟨f,collisionFlat_of_chronological_support f hs⟩ =
          ∫ x : Tuples (k+1), h (canonicalAbsoluteCoords k
            (relativeIncrement (fun i => (timeGaps x i).re) (spaceGaps x)))*f x) :
    EqOn g h (relativeChronological k) := by
  obtain ⟨F,hF,_⟩ := hS.exists_tempered_extension
  apply relative_density_unique (F := F) hg hh
  · intro f hc hs
    rw [hF (k+1) (fun _ => PUnit.unit) ⟨f,collisionFlat_of_chronological_support f hs⟩]
    exact hG f hc hs
  · intro f hc hs
    rw [hF (k+1) (fun _ => PUnit.unit) ⟨f,collisionFlat_of_chronological_support f hs⟩]
    exact hH f hc hs

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
