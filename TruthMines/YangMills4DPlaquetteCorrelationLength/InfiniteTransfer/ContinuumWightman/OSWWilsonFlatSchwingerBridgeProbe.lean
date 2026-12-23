import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeNativeMassShellProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalFlatAxiomsProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalWickRepresentativeProbe
import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ContinuumSchwingerBridge

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWConstructedWickPair OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness
open OSWForwardTubeCoreSpec OSWForwardTubeMassRegion OSWOriginalFlatInput OSWOriginalWickRepresentative

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

/-- Convergence is only on the original collision-flat tests.
No convergence or uniform estimates for contact terms are required. -/
def FlatSchwingerScaleConvergence {I : Type*} (l : Filter I)
    (S : I → ScalarFamily) (F : ScalarFamily) : Prop :=
  ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    Tendsto (fun i => S i n w f) l (𝓝 (F n w f))

/-- The normed, covariant, symmetric, clustering limit data on the
original flat space. The omitted reflection positivity is proved
from the reflected Wilson samples, not assumed in this input. -/
structure FlatScalarOSInputWithoutReflection (F : ScalarFamily) : Prop where
  normalized : ∀ (w : Fin 0 → PUnit) (f : Test 0), F 0 w f = f 0
  linear_growth : ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
    ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
      ‖F n w f‖ ≤ A * (n.factorial : ℝ)^b * osGrowthNorm (n*s) f
  translations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ a : Euclidean4, F n w f = F n w (translationTest n a f)
  rotations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 → F n w f = F n w (rotateTest n R f)
  permutations : ∀ n (w : Fin n → PUnit) (f : Test n), CollisionFlat f →
    ∀ p : Equiv.Perm (Fin n), F n w f = F n (w ∘ p) (permutationTest n p f)
  clustering : ∀ (x y : PositiveWord PUnit) (a : Euclidean4), a 0 = 0 → a ≠ 0 →
    Tendsto (fun r : ℝ => reflectedSpatialClusterMoment F x y (r • a)) atTop (𝓝 0)

theorem FlatScalarOSInputWithoutReflection.assemble {F : ScalarFamily}
    (h : FlatScalarOSInputWithoutReflection F)
    (hR : ReflectionPositiveSchwinger F) : CorrectedScalarOSAxioms F :=
  ⟨h.normalized,h.linear_growth,h.translations,h.rotations,hR,h.permutations,h.clustering⟩

/-- The exact measured sample API already used by the Wilson
construction suffices. The unreversed test is collision-flat because
the classical reversed test is and the one-block reversal is an
involution. Only limiting flat permutation covariance is used. -/
theorem wilson_flat_reflected_gram {I : Type*} {l : Filter I}
    {S : I → ScalarFamily} {F : ScalarFamily} {N : ℕ}
    (hlim : FlatSchwingerScaleConvergence l S F)
    (hF : FlatScalarOSInputWithoutReflection F)
    (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I → PositiveWord PUnit → futureObservables (SUN N))
    (hSample : WilsonReflectedApproximation l S μ s) :
    WilsonReflectedGramConvergence (F := F) l β μ law s := by
  have hK (x y : PositiveWord PUnit) :
      Tendsto (fun i => inner ℂ (localQ (law i) (s i x)) (localQ (law i) (s i y)))
        l (𝓝 (schwingerKernel F x y)) := by
    let f := combineTests ((rotateTest x.degree timeFlip x.test).postcompCLM
      Complex.conjCLE.toContinuousLinearMap) y.test
    let d := x.degree + y.degree
    let p := reverseFirstBlock x.degree y.degree
    have e : permutationTest d p f = reflectedTestPair timeFlip x.test y.test :=
      (reflectedTestPair_eq_permutation timeFlip x.test y.test).symm
    have hff : CollisionFlat (permutationTest d p f) := by
      rw [e]
      exact reflectedTestPair_collisionFlat x.future y.future
    have hf : CollisionFlat f := by
      have hInv : permutationTest d p.symm (permutationTest d p f) = f := by
        ext z
        simp only [permutationTest_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [← hInv]
      exact collisionFlat_permutation hff p.symm
    let w := Fin.append x.labels y.labels
    have hp := hF.permutations d w f hf p
    have hEq : F d w f = schwingerKernel F x y := by
      rw [hp,e,schwingerKernel,reflectedLabels_eq_comp]
    have h₁ : Tendsto (fun i => S i d w f) l (𝓝 (schwingerKernel F x y)) := by
      rw [← hEq]
      exact hlim _ _ _ hf
    simp only [localQ_inner]
    simpa only [sub_sub_cancel,sub_zero,d,w,f] using (h₁.sub (hSample x y))
  intro p q
  simp only [realizePolynomial_map,realizePolynomial_inner_sum,schwingerPair_eq_sum,Finsupp.sum]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    tendsto_const_nhds.mul (hK x y)

/-- Genuine Wilson conditional reconstruction with no full-test
contact-term control. The original flat limit must satisfy the
non-reflection OS hypotheses. Reflection positivity, the physical
time comparison and the same invariant mass lower bound are
constructed from the measured Wilson state approximations. -/
theorem wilson_flat_scaling_to_scalar_Wightman_and_same_massRegion
    {I : Type*} {l : Filter I} [l.NeBot]
    {S : I → ScalarFamily} (S₀ : OriginalScalarFamily)
    (hlim : ∀ n (w : Fin n → PUnit) (f : collisionFlatSubmodule n),
      Tendsto (fun i => S i n w f) l (𝓝 (S₀ n f)))
    (hS : FlatScalarOSInputWithoutReflection (ambientFamily S₀))
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I → PositiveWord PUnit → futureObservables (SUN N))
    (hVac : ∀ i, s i (vacuumWord PUnit) = vacuumObservable (SUN N))
    (hSample : WilsonReflectedApproximation l S μ s)
    (hMoment : WilsonAdvancingMomentLimits l (ambientFamily S₀) μ a s)
    (m : ℝ) (hm : 0 < m)
    (hDecay : ∀ f : TestPolynomial PUnit, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f)‖ ≤
        C * Real.exp (-m * (a i * n))) :
    ∃ h : CorrectedScalarOSAxioms (ambientFamily S₀),
      WilsonReflectedComparison l h.reflectedTimeData β μ law a s ∧
      ∃ (W : ScalarFamily) (hW : ScalarWightmanAxioms W),
        ConstructedWickPair (ambientFamily S₀) W ∧ NativeNonvacuumMassRegionBound hW m ∧
        ∀ (G : ScalarFamily) (V : ScalarTestAssignment),
          (∀ n (w : Fin n → PUnit) (f : collisionFlatSubmodule n), G n w f = S₀ n f) →
          RawFullWickPair G V → V = scalarTestValues W := by
  let F := ambientFamily S₀
  have hL : FlatSchwingerScaleConvergence l S F := by
    intro n w f hf
    let f₀ : collisionFlatSubmodule n := ⟨f,hf⟩
    change Tendsto (fun i => S i n w f) l (𝓝 (ambientFamily S₀ n w (f₀ : Test n)))
    rw [ambientFamily_restrict]
    exact hlim n w f₀
  have hG := wilson_flat_reflected_gram hL hS β μ law s hSample
  let h : CorrectedScalarOSAxioms F :=
    hS.assemble (reflection_positive_of_Wilson_reflected_gram β μ law s hG)
  let d := h.reflectedTimeData
  obtain ⟨hGap,hCompare⟩ := wilson_reflected_gap_of_gram d β μ law a ha ha0 s hVac hG hMoment m hm hDecay
  let T := intrinsicT d 1
  let Ω := intrinsicVacuum d
  have hNorm : ‖vacuumRestriction T Ω‖ ≤ Real.exp (-m) := by
    apply (real_spectrum_subset_iff_norm_le (vacuumRestriction T Ω)
      ((intrinsicT_isPositive d 1).orthogonalProjectionOnto_comp (vacuumOrthogonal Ω))
      (Real.exp_nonneg _)).mp
    simpa [T,Ω,d] using hGap.physical_gap 1
  obtain ⟨W,hW,hK,hU,hM⟩ := corrected_OSII_scalar_Wightman_inherits_OS_massRegion h hm hNorm
  refine ⟨h,hCompare,W,hW,hK,hM,fun G V hExt hV => ?_⟩
  have hh (n : ℕ) (f : Test n) (hf : CollisionFlat f) :
      G n (fun _ => PUnit.unit) f = F n (fun _ => PUnit.unit) f :=
    (hExt n _ ⟨f,hf⟩).trans (ambientFamily_restrict S₀ n _ ⟨f,hf⟩).symm
  exact hU V ((rawFullWickPair_congr_flat_representatives hh V).mp hV)

#print axioms wilson_flat_scaling_to_scalar_Wightman_and_same_massRegion
end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
