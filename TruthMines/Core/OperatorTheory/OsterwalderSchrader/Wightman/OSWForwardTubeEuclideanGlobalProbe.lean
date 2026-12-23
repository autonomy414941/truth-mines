module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanIntegrableProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCollisionConvergenceProbe

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeEuclideanDensity OSWForwardTubeEuclideanGrowth OSWForwardTubeEuclideanIntegrable
open OSWForwardTubeCollisionSupport OSWForwardTubeCollisionConvergence OSWCompactCutoff

namespace OSWForwardTubeEuclideanGlobal

private theorem tendsto_integral_removePair {n : ℕ} (D : Tuples n→ℂ) (hD : Measurable D)
    (a : 𝓢(Euclidean4,ℂ)) (hA : tsupport (a:Euclidean4→ℂ)⊆Metric.closedBall 0 2)
    {i j : Fin n} (hij : i≠j) (f : Test n) (hf : CollisionFlat f) (hI : Integrable (fun X=>D X*f X)) :
    Tendsto (fun s : ℝ=>∫ X,D X*removePair a i j s f X) atTop (𝓝 (∫ X,D X*f X)) := by
  let A := SchwartzMap.seminorm ℂ 0 0 a
  have hAn (x : Euclidean4) : ‖a x‖≤A := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 a x
  apply tendsto_integral_filter_of_dominated_convergence (fun X=>(1+A)*‖D X*f X‖)
  · exact Filter.Eventually.of_forall fun s=>(hD.mul (removePair a i j s f).continuous.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s=>Filter.Eventually.of_forall fun X=>?_
    rw [removePair_apply,show D X*((1-a (s • (X j-X i)))*f X)=(1-a (s • (X j-X i)))*(D X*f X) by ring,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by simp only [norm_one]; exact add_le_add_right (hAn _) _)
  · exact hI.norm.const_mul _
  · filter_upwards with X
    have hEvt : ∀ᶠ s : ℝ in atTop,D X*removePair a i j s f X=D X*f X := by
      by_cases hN : X i≠X j
      · filter_upwards [gapMask_eventually_zero a hA hN] with s hs
        simp [removePair_apply,hs]
      · have h₀ := (hf X ⟨i,j,hij,not_ne_iff.mp hN⟩).1
        exact Filter.Eventually.of_forall fun s=>by simp [removePair_apply,h₀]
    exact tendsto_const_nhds.congr' (hEvt.mono fun _ h=>h.symm)

/-- Every compact collision-flat test, including tests whose topological
support meets the diagonals, is reproduced by the globally glued Wick density. -/
theorem wickEuclideanDensity_compact_flat_testing {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (f : Test (k+1)) (hf : CollisionFlat f) (hC : HasCompactSupport (f:Tuples (k+1)→ℂ)) :
    F (k+1) (fun _=>PUnit.unit) f=∫ X,wickEuclideanDensity W X*f X := by
  classical
  obtain ⟨a,_,hA,hOne⟩ := exists_schwartz_mask
    (E:=Euclidean4) (K:=Metric.closedBall 0 1) (U:=Metric.ball 0 2)
    (isCompact_closedBall _ _) Metric.isOpen_ball (Metric.closedBall_subset_ball (by norm_num))
  have hA' := hA.trans Metric.ball_subset_closedBall
  let S := F (k+1) (fun _=>PUnit.unit)
  let D : Tuples (k+1)→ℂ := wickEuclideanDensity W
  have hD : Measurable D := wickEuclideanDensity_measurable h hW hInv k
  have H (allowed : Finset (Pairs (k+1))) :
      ∀ q : Test (k+1),CollisionFlat q → HasCompactSupport (q:Tuples (k+1)→ℂ) →
        (∀ ij : Pairs (k+1),ij∉allowed → tsupport (q:Tuples (k+1)→ℂ)⊆{X | X ij.val.1≠X ij.val.2}) →
        S q=∫ X,D X*q X := by
    induction allowed using Finset.induction_on with
    | empty =>
      intro q _ hCQ hS
      refine (wickEuclideanDensity_compact_testing h hW hInv q hCQ ?_).2
      intro X hX
      change Function.Injective X
      intro i j e
      by_contra hne
      let ij : Pairs (k+1) := ⟨(i,j),hne⟩
      exact (hS ij (Finset.notMem_empty ij) hX) e
    | @insert ij allowed hn ih =>
      intro q hq hCq hS
      let u (s : ℝ) := removePair a ij.val.1 ij.val.2 s q
      have H1 : Tendsto (fun s : ℝ=>S (u s)) atTop (𝓝 (S q)) :=
        (S.continuous.tendsto q).comp (removePair_tendsto a hA' ij.property q hq)
      have H2 := tendsto_integral_removePair D hD a hA' (i:=ij.val.1) (j:=ij.val.2) ij.property q hq
        (wickEuclideanDensity_integrable h hW hInv q hq)
      have e (s : ℝ) : S (u s)=∫ X,D X*u s X := by
        apply ih _ (removePair_collisionFlat a _ _ _ q hq)
        · exact hCq.of_isClosed_subset isClosed_closure (removePair_support a _ _ _ q)
        · intro ij' hAllowed
          by_cases E : ij'=ij
          · subst ij'; exact removePair_separates a hOne _ _ _ q
          · have hn' : ij'∉insert ij allowed := by simp [E,hAllowed]
            exact (removePair_support a _ _ _ _).trans (hS ij' hn')
      exact tendsto_nhds_unique H1 (H2.congr' (Filter.Eventually.of_forall fun s=>(e s).symm))
  exact H Finset.univ f hf hC (fun ij hn=>(hn (Finset.mem_univ ij)).elim)

theorem wickEuclideanDensity_flat_testing {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (f : Test (k+1)) (hf : CollisionFlat f) :
    Integrable (fun X=>wickEuclideanDensity W X*f X) ∧
      F (k+1) (fun _=>PUnit.unit) f=∫ X,wickEuclideanDensity W X*f X := by
  have hI := wickEuclideanDensity_integrable h hW hInv f hf
  refine ⟨hI,?_⟩
  obtain ⟨a,hCA,_,hA⟩ := exists_schwartz_mask
    (E:=Tuples (k+1)) (K:=({0}:Set (Tuples (k+1)))) (U:=Metric.ball 0 1)
    isCompact_singleton Metric.isOpen_ball (by simp)
  have ha₀ : a 0=1 := hA (mem_singleton 0)
  let v (t : ℝ) : Test (k+1) := OSWCompactCutoff.dilationSchwartzCutoff (a:Tuples (k+1)→ℂ) hCA a.smooth' f t
  let S := F (k+1) (fun _=>PUnit.unit)
  let D : Tuples (k+1)→ℂ := wickEuclideanDensity W
  have hD : Measurable D := wickEuclideanDensity_measurable h hW hInv k
  have he (t : ℝ) (X : Tuples (k+1)) : v t X=a (t • X)*f X := by
    by_cases ht : t=0 <;> simp [v,OSWCompactCutoff.dilationSchwartzCutoff,ht,ha₀,Pi.mul_apply]
  have hVp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),S (v t)=∫ X,D X*v t X := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t∈Ioi (0:ℝ))
    apply wickEuclideanDensity_compact_flat_testing h hW hInv
    · apply collisionFlat_of_mul hf (g:=fun X=>a (t • X)) _ (he t)
      exact a.smooth'.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : Tuples (k+1)=>t).smul contDiff_id)
    · have eqv : (v t:Tuples (k+1)→ℂ)=fun X=>a (t • X)*f X := funext (he t)
      rw [eqv]
      exact (hCA.comp_smul ht.ne').mul_right (f':=(f:Tuples (k+1)→ℂ))
  have H1 : Tendsto (fun t=>S (v t)) (𝓝[>] (0:ℝ)) (𝓝 (S f)) :=
    (S.continuous.tendsto f).comp ((OSWCompactCutoff.dilationSchwartzCutoff_tendsto (a:Tuples (k+1)→ℂ)
      hCA a.smooth' ha₀ f).mono_left nhdsWithin_le_nhds)
  let A := SchwartzMap.seminorm ℂ 0 0 a
  have hAn (X : Tuples (k+1)) : ‖a X‖≤A := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 a X
  have H2 : Tendsto (fun t=>∫ X,D X*v t X) (𝓝[>] (0:ℝ)) (𝓝 (∫ X,D X*f X)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun X=>A*‖D X*f X‖)
    · exact Filter.Eventually.of_forall fun t=>(hD.mul (v t).continuous.measurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t=>Filter.Eventually.of_forall fun X=>?_
      rw [he,show D X*(a (t • X)*f X)=a (t • X)*(D X*f X) by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right (hAn _) (norm_nonneg _)
    · exact hI.norm.const_mul _
    · filter_upwards with X
      have H : Continuous (fun t : ℝ=>D X*(a (t • X)*f X)) :=
        continuous_const.mul ((a.continuous.comp (continuous_id.smul continuous_const)).mul continuous_const)
      simpa only [he,zero_smul,ha₀,one_mul] using (H.tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique H1 (H2.congr' (hVp.mono fun _ h=>h.symm))

end OSWForwardTubeEuclideanGlobal
