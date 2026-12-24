module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGrowth

/-! Canonical real Schwinger density, chronological flat tests and the uniform TE0 growth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

/-- The actual A0 density chosen once, with a measurable zero extension
outside the real strict chronological chamber. -/
def canonicalRealDensity {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (n : ℕ) :
    Eucl (n*4) → ℂ :=
  (canonicalChronological n).indicator ((canonical_OS_all_compact_density h n).choose)

theorem canonicalRealDensity_analytic {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (n : ℕ) :
    AnalyticOnNhd ℝ (canonicalRealDensity h n) (canonicalChronological n) := by
  have ha := (canonical_OS_all_compact_density h n).choose_spec.1
  intro x hx
  apply (ha x hx).congr
  filter_upwards [(canonicalChronological_isOpen n).mem_nhds hx] with y hy
  exact (indicator_of_mem hy _).symm

theorem canonicalRealDensity_measurable {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (n : ℕ) :
    Measurable (canonicalRealDensity h n) := by
  have ha := (canonical_OS_all_compact_density h n).choose_spec.1
  classical
  have hm := ha.continuousOn.measurable_piecewise
    (continuous_const.continuousOn (s := (canonicalChronological n)ᶜ) :
      ContinuousOn (fun _ : Eucl (n*4) => (0:ℂ)) (canonicalChronological n)ᶜ)
    (canonicalChronological_isOpen n).measurableSet
  change Measurable ((canonicalChronological n).piecewise ((canonical_OS_all_compact_density h n).choose) (fun _ => 0))
  exact hm

theorem canonicalRealDensity_compact {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (n : ℕ)
    (f : 𝓢(Eucl (n*4),ℂ)) (hc : HasCompactSupport (f : Eucl (n*4) → ℂ))
    (hs : tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n) :
    canonicalAbsoluteDistribution F n f = ∫ y, canonicalRealDensity h n y*f y := by
  rw [(canonical_OS_all_compact_density h n).choose_spec.2 f hc hs]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y∈tsupport (f : Eucl (n*4) → ℂ)
  · rw [canonicalRealDensity,indicator_of_mem (hs hy)]
  · simp only [image_eq_zero_of_notMem_tsupport hy,mul_zero]

/-- The canonical A0 density and every local continuous
representative of the same original test functional agree on their
common open chronological neighbourhood. -/
theorem canonicalRealDensity_eq_local {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} {U : Set (Eucl (n*4))} {g : Eucl (n*4) → ℂ}
    (hU : IsOpen U) (hg : ContinuousOn g U)
    (hG : ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y) :
    EqOn (canonicalRealDensity h n) g (canonicalChronological n ∩ U) :=
  canonical_OS_density_eq_local (canonicalRealDensity_analytic h n).continuousOn
    (canonicalRealDensity_compact h n) hU hg hG

/-- The original absolute-coordinate chronological density, zero outside
the chronological chamber. -/
def correctedPhysicalDensity {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (n : ℕ) (X : Tuples n) : ℂ :=
  canonicalRealDensity h n (canonicalAbsoluteCoords n X)

theorem correctedPhysicalDensity_continuousAt {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} {X : Tuples n} (hX : strictChronological X) :
    ContinuousAt (correctedPhysicalDensity h n) X := by
  have hx : canonicalAbsoluteCoords n X ∈ canonicalChronological n := by
    change strictChronological ((canonicalAbsoluteCoords n).symm (canonicalAbsoluteCoords n X))
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  exact ((canonicalRealDensity_analytic h n _ hx).continuousAt).comp
    ((canonicalAbsoluteCoords n).continuous.continuousAt)

theorem correctedPhysicalDensity_measurable {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (n : ℕ) : Measurable (correctedPhysicalDensity h n) :=
  (canonicalRealDensity_measurable h n).comp (canonicalAbsoluteCoords n).continuous.measurable

abbrev relativeTimes {k : ℕ} (X : Tuples (k+1)) : Fin k → ℝ :=
  fun i => (timeGaps X i).re

theorem chronological_iff_positive_relativeTimes {k : ℕ} (X : Tuples (k+1)) :
    strictChronological X ↔ ∀ i, 0 < relativeTimes X i := by
  unfold strictChronological
  rw [Fin.strictMono_iff_lt_succ]
  simp only [relativeTimes,timeGaps,Complex.ofReal_re,sub_pos]

/-- The actual all-degree real relative Schwinger function, with the
same canonical density and actual gap reading. -/
def actualRealSchwinger {F : ScalarFamily} (h : ScalarOSAnalyticInput F) {k : ℕ}
    (t : Fin k → ℝ) (x : Fin k → SpatialGap) : ℂ :=
  relativeDensity (canonicalRealDensity h (k+1))
    (canonicalAbsoluteCoords k (relativeIncrement t x))

/-- The open real chamber of strictly positive successive time gaps. -/
def strictRelativeTimes (k : ℕ) : Set (Fin k→ℝ) := {t | ∀ i,0<t i}

/-- The canonical relative density is jointly analytic in the actual
real time and spatial gap coordinates. -/
theorem actualRealSchwinger_analytic {F : ScalarFamily} (h : ScalarOSAnalyticInput F) (k : ℕ) :
    AnalyticOnNhd ℝ (fun w : (Fin k→ℝ)×(Fin k→SpatialGap) => actualRealSchwinger h w.1 w.2)
      (strictRelativeTimes k ×ˢ (univ : Set (Fin k→SpatialGap))) := by
  let L := (canonicalAbsoluteCoords k).toContinuousLinearMap.comp (relativeIncrementCLM k)
  intro w hw
  have hL : L w ∈ relativeChronological k := by
    change canonicalAbsoluteCoords k (relativeIncrement w.1 w.2) ∈ relativeChronological k
    rw [relativeChronological_iff,ContinuousLinearEquiv.symm_apply_apply]
    exact hw.1
  exact ((relativeDensity_analytic (canonicalRealDensity_analytic h (k+1))) _ hL).comp
    (L.analyticAt w)

/-- The chosen density is zero outside the strictly chronological chamber. -/
theorem actualRealSchwinger_zero {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {k : ℕ} (t : Fin k→ℝ) (x : Fin k→SpatialGap)
    (ht : t ∉ strictRelativeTimes k) : actualRealSchwinger h t x = 0 := by
  have hn : canonicalAbsoluteCoords k (relativeIncrement t x) ∉ relativeChronological k := by
    rw [relativeChronological_iff,ContinuousLinearEquiv.symm_apply_apply]
    exact ht
  exact indicator_of_notMem
    (show relativeCoordLift k (canonicalAbsoluteCoords k (relativeIncrement t x)) ∉
      canonicalChronological (k+1) from hn) _

theorem physicalDensity_eq_real_schwinger {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {k : ℕ} (X : Tuples (k+1)) :
    correctedPhysicalDensity h (k+1) X =
      actualRealSchwinger h (relativeTimes X) (spaceGaps X) := by
  by_cases hX : strictChronological X
  · exact canonical_density_relative h (canonicalRealDensity_analytic h (k+1)).continuousOn
      (canonicalRealDensity_compact h (k+1)) hX
  · have h₁ : canonicalAbsoluteCoords (k+1) X ∉ canonicalChronological (k+1) := by
      change ¬ strictChronological ((canonicalAbsoluteCoords (k+1)).symm (canonicalAbsoluteCoords (k+1) X))
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    have h₂ : canonicalAbsoluteCoords k (relativeIncrement (relativeTimes X) (spaceGaps X)) ∉
        relativeChronological k := by
      rw [relativeChronological_iff,ContinuousLinearEquiv.symm_apply_apply]
      intro hpos
      exact hX ((chronological_iff_positive_relativeTimes X).mpr (fun i => by
        simpa [relativeIncrement] using hpos i))
    simp only [correctedPhysicalDensity,canonicalRealDensity,indicator_of_notMem h₁]
    simp only [actualRealSchwinger,relativeDensity,Function.comp_apply,canonicalRealDensity]
    exact (indicator_of_notMem (show relativeCoordLift k (canonicalAbsoluteCoords k
      (relativeIncrement (relativeTimes X) (spaceGaps X))) ∉ canonicalChronological (k+1) from h₂)
      ((canonical_OS_all_compact_density h (k+1)).choose)).symm

theorem actualRealSchwinger_compact {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {k : ℕ} (f : Test (k+1)) (hc : HasCompactSupport (f : Tuples (k+1) → ℂ))
    (hs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {X | strictChronological X}) :
    F (k+1) (fun _ => PUnit.unit) f =
      ∫ X : Tuples (k+1), actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X := by
  rw [canonical_OS_density_absolute_test (canonicalRealDensity_compact h (k+1)) f hc hs]
  apply integral_congr_ae
  filter_upwards [] with X
  exact congrArg (fun v : ℂ => v*f X) (physicalDensity_eq_real_schwinger h X)

theorem actualRealSchwinger_growth {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
        ‖actualRealSchwinger h t x‖ ≤ A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k) := by
  obtain ⟨M,B,A,C,hM,hA,hC,hBound⟩ := corrected_OS_relative_real_growth h
  refine ⟨M,B,A,C,hM,hA,hC,fun k => ?_⟩
  exact hBound k (relativeDensity (canonicalRealDensity h (k+1)))
    (relativeDensity_analytic (canonicalRealDensity_analytic h (k+1))).continuousOn
    (actualRealSchwinger_compact h)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

def ChronologicalFlat {n : ℕ} (f : Test n) : Prop :=
  ∀ X : Tuples n, ¬strictChronological X →
    f X = 0 ∧ ∀ j : ℕ, iteratedFDeriv ℝ j (f : Tuples n → ℂ) X = 0

theorem ChronologicalFlat.collisionFlat {n : ℕ} {f : Test n} (hf : ChronologicalFlat f) :
    CollisionFlat f := by
  intro X hX
  obtain ⟨i,j,hij,he⟩ := hX
  apply hf X
  intro hChron
  exact hij (hChron.injective (congrArg (fun y : Euclidean4 => y 0) he))

theorem chronologicalFlat_of_tsupport {n : ℕ} (f : Test n)
    (hs : tsupport (f : Tuples n → ℂ) ⊆ {X | strictChronological X}) :
    ChronologicalFlat f := by
  intro X hX
  have hn : X ∉ tsupport (f : Tuples n → ℂ) := fun hx => hX (hs hx)
  refine ⟨image_eq_zero_of_notMem_tsupport hn,fun j => ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_iteratedFDeriv_subset j h))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
