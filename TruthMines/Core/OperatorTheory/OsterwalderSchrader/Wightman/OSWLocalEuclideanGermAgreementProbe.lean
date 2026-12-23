module


public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWLocalEuclideanDensityProbe
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap ContDiff BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization OSWLocalEuclideanDensity

namespace OSWLocalEuclideanGermAgreement
set_option maxHeartbeats 440000

theorem chartDomain_isOpen {n : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n)) :
    IsOpen (chartDomain R σ) := by
  let Q := canonicalAbsoluteCoords n
  let P := orderedChart n R σ
  have hE : chartDomain R σ=(Q ∘ P) ⁻¹' canonicalChronological n := by
    ext X
    change (StrictMono (fun i=>P X i 0)) ↔ strictChronological (Q.symm (Q (P X)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hE]
  exact (canonicalChronological_isOpen n).preimage (Q.continuous.comp P.continuous)

private theorem continuous_eqOn_of_test_integrals {d : ℕ}
    {U : Set (Eucl d)} (hU : IsOpen U) (D₁ D₂ : Eucl d→ℂ) (hc₁ : ContinuousOn D₁ U) (hc₂ : ContinuousOn D₂ U)
    (hEq : ∀ f : 𝓢(Eucl d,ℂ), HasCompactSupport (f : Eucl d→ℂ) → tsupport (f : Eucl d→ℂ) ⊆ U →
      (∫ x,D₁ x*f x)=∫ x,D₂ x*f x) :
    EqOn D₁ D₂ U := by
  intro x hx
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hU x hx
  let b : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  let A := Metric.ball x (r/4)
  have hxA : x∈A := Metric.mem_ball_self (by linarith)
  have hA : A⊆U := (Metric.ball_subset_ball (by linarith : r/4≤r)).trans hR
  have hB : tsupport (b : Eucl d→ℝ)⊆U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by linarith : r/2<r)).trans hR
  have hb (z : Eucl d) (hz : z∈A) : b z=1 :=
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  let C (D : Eucl d→ℂ) (z : Eucl d) : ℂ := (b z:ℂ)*D z
  have hC (D : Eucl d→ℂ) (hc : ContinuousOn D U) : Continuous (C D) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z∈U
    · exact (Complex.continuous_ofReal.comp b.continuous).continuousAt.mul
        ((hc z hz).continuousAt (hU.mem_nhds hz))
    have hn : z∉tsupport (b : Eucl d→ℝ) := fun hy=>hz (hB hy)
    have he : C D=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport (b : Eucl d→ℝ)).isOpen_compl.mem_nhds hn] with y hy
      have hh : b y=0 := image_eq_zero_of_notMem_tsupport hy
      simp [C,hh]
    exact continuousAt_const.congr he.symm
  have hCEC (D : Eucl d→ℂ) (f : 𝓢(Eucl d,ℂ)) (hf : tsupport (f : Eucl d→ℂ)⊆A) :
      (∫ z,C D z*f z)=∫ z,D z*f z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases hz : z∈tsupport (f : Eucl d→ℂ)
      · simp [C,hb z (hf hz)]
      · simp [image_eq_zero_of_notMem_tsupport hz]
  have hzero : EqOn (C D₁) (C D₂) A :=
    continuous_representatives_eqOn Metric.isOpen_ball (hC D₁ hc₁) (hC D₂ hc₂)
      (fun f hc hs => (hCEC D₁ f hs).trans ((hEq f hc (hs.trans hA)).trans (hCEC D₂ f hs).symm))
  simpa [C,hb x hxA] using hzero hxA

/-- Two rotated, permuted chronological charts share the same local
density wherever they overlap. The Euclidean symmetry is used on
the original distribution, with compact collision-flat tests. -/
theorem chartDensities_eqOn {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {k : ℕ} (R S : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ τ : Equiv.Perm (Fin (k+1)))
    (hR : LinearMap.det R.toLinearMap=1) (hS : LinearMap.det S.toLinearMap=1) :
    EqOn (chartDensity h (Nat.succ_pos k) R σ) (chartDensity h (Nat.succ_pos k) S τ)
      (chartDomain R σ ∩ chartDomain S τ) := by
  let Q := canonicalAbsoluteCoords (k+1)
  let V := chartDomain R σ ∩ chartDomain S τ
  let U := Q.symm ⁻¹' V
  let D₁ := chartDensity h (Nat.succ_pos k) R σ
  let D₂ := chartDensity h (Nat.succ_pos k) S τ
  let C₁ := D₁ ∘ Q.symm
  let C₂ := D₂ ∘ Q.symm
  have hV : IsOpen V := (chartDomain_isOpen R σ).inter (chartDomain_isOpen S τ)
  have hU : IsOpen U := hV.preimage Q.symm.continuous
  let L : Flat (k+1)≃ₗᵢ[ℝ]Eucl ((k+1)*4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : (Fin (k+1)×Fin 4)≃Fin ((k+1)*4))
  have hVol : MeasurePreserving Q :=
    L.measurePreserving.comp (OSWPhysicalFlatVolume.flat_preserves_actual_volume (k+1))
  have h₁ : ContinuousOn C₁ U := ((chartDensity_analytic h (Nat.succ_pos k) R σ).continuousOn.mono
    (show V⊆chartDomain R σ from inter_subset_left)).comp Q.symm.continuous.continuousOn (fun X hX=>hX)
  have h₂ : ContinuousOn C₂ U := ((chartDensity_analytic h (Nat.succ_pos k) S τ).continuousOn.mono
    (show V⊆chartDomain S τ from inter_subset_right)).comp Q.symm.continuous.continuousOn (fun X hX=>hX)
  have he : EqOn C₁ C₂ U := continuous_eqOn_of_test_integrals hU _ _ h₁ h₂ (by
    intro f _ hf
    let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Q f
    have hg : tsupport (g : Tuples (k+1)→ℂ)⊆V := by
      change tsupport ((f : Eucl ((k+1)*4)→ℂ) ∘ Q.toHomeomorph)⊆V
      rw [tsupport_comp_eq_preimage (f : Eucl ((k+1)*4)→ℂ) Q.toHomeomorph]
      intro X hX
      have hQX := hf hX
      change Q.symm (Q X)∈V at hQX
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hQX
    have hInt (D : Tuples (k+1)→ℂ) : (∫ Y,D (Q.symm Y)*f Y)=∫ X,D X*g X := by
      rw [←hVol.integral_comp Q.toHomeomorph.measurableEmbedding (fun Y=>D (Q.symm Y)*f Y)]
      simp only [ContinuousLinearEquiv.symm_apply_apply,g,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply]
    change (∫ Y,D₁ (Q.symm Y)*f Y)=∫ Y,D₂ (Q.symm Y)*f Y
    rw [hInt D₁,hInt D₂]
    exact (chartDensity_represents_original h R σ hR g (hg.trans inter_subset_left)).symm.trans
      (chartDensity_represents_original h S τ hS g (hg.trans inter_subset_right)))
  intro X hX
  have HH : Q X∈U := by
    change Q.symm (Q X)∈V
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  simpa only [C₁,C₂,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using he HH

end OSWLocalEuclideanGermAgreement
