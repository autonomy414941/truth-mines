import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWWickCovariantSuffixProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWMacroLocalSupportProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCompactZeroLocalizationProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualEqualTimeSymmetryProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology NNReal SchwartzMap InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWNonseparatedSuffix OSWPointJetsComplex OSWMacroLocalSupport
open OSWMacroDirections (timelikeFuture)
open OSWWickCovariantSuffix OSWCompactZeroLocalization OSWActualEqualTimeSymmetry
open OSWActualRealRotation OSWAbsoluteNormalization OSWActualTemporalBoundary
open OSWNativeWickCluster

namespace BorchersSchwartzProbe
set_option maxHeartbeats 1000000

private theorem suffixAt_invariant_swap {n : ℕ} (i j : Fin n) (hj : j.val=i.val+1)
    {m : ℕ} (hm : m≠j.val) (a : Euclidean4) (r : Fin n) :
    suffixAt n m a ((Equiv.swap i j).symm r)=suffixAt n m a r := by
  have hIJ : (m ≤ i.val) ↔ m ≤ j.val := by omega
  by_cases hi : r=i
  · subst r
    simp [suffixAt,hIJ]
  by_cases hJ : r=j
  · subst r
    simp [suffixAt,hIJ]
  simp [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hi hJ]

private theorem permutationTest_shift_fixed {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Tuples n) (h : ∀ r,a (σ.symm r)=a r) (f : Test n) :
    permutationTest n σ (shiftTest a f)=shiftTest a (permutationTest n σ f) := by
  ext x
  simp only [permutationTest_apply,shiftTest_apply]
  congr 1
  funext j
  change x (σ.symm j)-a j=x (σ.symm j)-a (σ.symm j)
  rw [h]

/-- Local commutativity on the same actual Wick boundary, with arbitrary
full Schwartz tests and arbitrary adjacent spacelike arguments. The analytic
line test never advances a cut lying between the two swapped arguments. -/
theorem actual_Wick_boundary_local {F W : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hTime : G.timeAction=intrinsicPhysicalTime h.reflectedTimeData) : WLocal W := by
  intro N
  cases N with
  | zero => exact fun i=>Fin.elim0 i
  | succ N =>
    cases N with
    | zero => intro i j hj; omega
    | succ n =>
      intro i j hj f hf
      let σ := Equiv.swap i j
      let T : Test (n+2) →L[ℂ] ℂ := W (n+2) (fun _=>PUnit.unit)
      let D : Test (n+2) →L[ℂ] ℂ := T.comp (permutationTest (n+2) σ)-T
      have hD (p : Test (n+2)) : D p=T (permutationTest (n+2) σ p)-T p := rfl
      have hSeed (x : Tuples (n+2)) (ht : ∀ r,x r 0=0) (hI : Function.Injective x) :
          ∃ U : Set (Tuples (n+2)),IsOpen U ∧ x∈U ∧
            ∀ p : Test (n+2),tsupport (p : Tuples (n+2)→ℂ) ⊆ U → D p=0 := by
        obtain ⟨U,hU,hx,hEq⟩ := actual_equal_time_local_symmetry h K hTrace hW x ht hI
        exact ⟨U,hU,hx,fun p hp=>sub_eq_zero.mpr (hEq σ p hp)⟩
      have hLine (m : ℕ) (hm : m ≤ n+2) (hNo : m≠j.val) (a : Euclidean4) (ha : a∈timelikeFuture)
          (p : Test (n+2)) (hp : HasCompactSupport (p : Tuples (n+2)→ℂ))
          (hE : ∀ᶠ t : ℝ in 𝓝 0,D (shiftTest (suffixAt (n+2) m (t • a)) p)=0) :
          ∀ t : ℝ,D (shiftTest (suffixAt (n+2) m (t • a)) p)=0 := by
        have hEq (t : ℝ) : D (shiftTest (suffixAt (n+2) m (t • a)) p)=
            T (shiftTest (suffixAt (n+2) m (t • a)) (permutationTest (n+2) σ p))-
            T (shiftTest (suffixAt (n+2) m (t • a)) p) := by
          rw [hD,permutationTest_shift_fixed σ _ (suffixAt_invariant_swap i j hj hNo (t • a))]
        simp_rw [hEq,sub_eq_zero] at hE ⊢
        exact actual_Wick_joint_timelike_suffix_line_unique h G hTime hInv hm a ha _ p
          (permutationTest_compact σ hp) hp hE
      have hDinv (g : ProperPoincare) (p : Test (n+2)) : D (affineGrade g (n+2) p)=D p := by
        rw [hD,hD,←affineGrade_perm]
        change W (n+2) _ (affineGrade g (n+2) (permutationTest (n+2) σ p))-
          W (n+2) _ (affineGrade g (n+2) p)=_
        rw [hInv,hInv]
        rfl
      have hLocal (X : Tuples (n+2)) (hX : intervalSquare (X i-X j) < 0) :
          ∃ V : Set (Tuples (n+2)),IsOpen V ∧ X∈V ∧
            ∀ p : Test (n+2),HasCompactSupport (p : Tuples (n+2)→ℂ) →
              tsupport (p : Tuples (n+2)→ℂ) ⊆ V → D p=0 := by
        obtain ⟨u,hu,r,hr,hZero⟩ := OSWProperLorentzGeneration.boost_sends_spacelike_to_spatial (X i-X j) hX
        let B := properBoost u hu r hr
        let Y := affineTuple B (n+2) X
        have hT : Y i 0=Y j 0 := by
          simp only [Y,affineTuple_apply]
          change WightmanLightConeProbe.boost u hu r hr.ne' (X i) 0=
            WightmanLightConeProbe.boost u hu r hr.ne' (X j) 0
          rw [map_sub] at hZero
          exact sub_eq_zero.mp hZero
        have hNe : Y i≠Y j := by
          intro e
          have hX0 : X i=X j := (B:Affine4).injective (by simpa only [Y,affineTuple_apply] using e)
          rw [hX0,sub_self] at hX
          simp [WightmanLightConeProbe.intervalSquare] at hX
        obtain ⟨U,hU,hYU,hUD⟩ := local_zero_from_macro_seed i j hj D hLine hSeed Y hT hNe
        refine ⟨affineTuple B (n+2) ⁻¹' U,hU.preimage (affineTuple B (n+2)).continuous,hYU,
          fun p hp hP=>?_⟩
        rw [←hDinv B p]
        apply hUD (affineGrade B (n+2) p) (affineGrade_compact B _ hp)
        rw [affineGrade_support]
        rintro _ ⟨q,hq,rfl⟩
        exact hP hq
      exact sub_eq_zero.mp (zero_of_local_compact_tests D hLocal f hf)

/-- The physical Wightman cluster law along every strict spacelike ray. -/
def ActualSpacelikeWightmanCluster (W : ScalarFamily) : Prop :=
  ∀ (m n : ℕ) (f : Test m) (g : Test n) (a : Euclidean4), intervalSquare a < 0 →
    Tendsto (fun r : ℝ => W (m+n) (fun _=>PUnit.unit)
      (combineTests f (translationTest n (r • a) g))) atTop
      (𝓝 (W m (fun _=>PUnit.unit) f*W n (fun _=>PUnit.unit) g))

theorem actual_spacelike_cluster_of_spatial {W : ScalarFamily} (hInv : WInvariant W)
    (hC : ActualSpatialWightmanCluster W) : ActualSpacelikeWightmanCluster W := by
  intro m n f g a ha
  obtain ⟨u,hu,r,hr,hZero⟩ := OSWProperLorentzGeneration.boost_sends_spacelike_to_spatial a ha
  let B := properBoost u hu r hr
  let b := (B : Affine4).linear a
  have hb : b≠0 := by
    intro hb
    have ha0 : a=0 := (B:Affine4).linear.injective (by simpa only [map_zero] using hb)
    rw [ha0] at ha
    simp [WightmanLightConeProbe.intervalSquare] at ha
  have hC' := hC m n (affineGrade B m f) (affineGrade B n g) b hZero hb
  have he (t : ℝ) :
      W (m+n) (fun _=>PUnit.unit)
        (combineTests (affineGrade B m f) (translationTest n (t • b) (affineGrade B n g))) =
      W (m+n) (fun _=>PUnit.unit) (combineTests f (translationTest n (t • a) g)) := by
    rw [←hInv B (m+n) (combineTests f (translationTest n (t • a) g))]
    rw [affineGrade_prod,affineGrade_uniform_translation,map_smul]
  rw [hInv B m f,hInv B n g] at hC'
  exact hC'.congr' (Eventually.of_forall he)

/-- Corrected scalar OS II reconstruction on the actual joint tempered
boundary. Its positive normalized Borchers functional, physical Lorentz
covariance, local commutativity, spacelike cluster and full cone spectrum
all concern the same W, whose real trace recovers the original OS data.
No statement of existence of such data for a continuum gauge model is used. -/
theorem corrected_OSII_actual_Wightman {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (K : TemperedSchwingerTimeTube F) (W : ScalarFamily)
      (hPos : PositiveWightman W) (hInv : WInvariant W),
        (∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) ∧
        IsAbsoluteWickBoundary K W ∧ WLocal W ∧ ActualSpacelikeWightmanCluster W ∧
        (∀ x y : H hPos,
          Distribution.dsupport (fun q : WightmanLightConeProbe.ST =>
            (𝓕 (WightmanLightConeProbe.embeddedCoeff (translationCoeff hPos hInv x y)
              (translationCoeff_memLp hPos hInv x y))) q) ⊆ forwardCone) := by
  obtain ⟨K,hAnalytic,hTrace⟩ := corrected_OSII_tempered_time_tube_with_real_trace h.analyticInput
  obtain ⟨W,hW,G,hTime,hClu⟩ := actual_Wick_continuum_spatial_cluster h K hAnalytic hTrace
  let hPos : PositiveWightman W := positiveWightman_of_grade_gram W G.q G.hermitian G.vacuum_values G.gram
  have hInv : WInvariant W := by
    apply WInvariant_of_actual_rigid_and_boost
      (actual_absolute_Wick_translationInvariant hW)
      (fun R hR hFix => actual_absolute_Wick_spatialRotation h K hTrace hW R hR hFix)
    intro u hu s n f
    exact OSWFiniteBoost.actual_Wick_boundary_finite_boost h K hTrace hW u hu s f
  exact ⟨K,W,hPos,hInv,hTrace,hW,actual_Wick_boundary_local h K hTrace hW hInv G hTime,
    actual_spacelike_cluster_of_spatial hInv hClu,actual_Wick_forwardSpectrum_of_covariance G hPos hInv⟩

#print axioms actual_Wick_boundary_local
#print axioms actual_spacelike_cluster_of_spatial
#print axioms corrected_OSII_actual_Wightman
end BorchersSchwartzProbe
