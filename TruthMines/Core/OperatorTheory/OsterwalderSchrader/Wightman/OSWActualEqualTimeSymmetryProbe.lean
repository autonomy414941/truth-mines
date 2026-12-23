module


public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWLocalEuclideanGermAgreementProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWDistinctEuclideanChartProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWLocalWickLineProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualAbsoluteBoundaryLegacy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap BigOperators NNReal ENNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWActualTemporalBoundary
open OSWLocalEuclideanDensity OSWLocalEuclideanGermAgreement OSWDistinctEuclideanChart
open OSWTestedLocalTaylor OSWLocalWickLine

namespace OSWActualEqualTimeSymmetry
set_option maxHeartbeats 650000

private def onlyTime {n : ℕ} (X : Tuples n) : Tuples n := fun i=>timeVector (X i 0)

private def onlySpace {n : ℕ} (X : Tuples n) : Tuples n := X-onlyTime X

private theorem onlyTime_cont {n : ℕ} : Continuous (onlyTime : Tuples n→Tuples n) := by
  apply continuous_pi
  intro i
  have h (X : Tuples n) : onlyTime X i=X i 0 • timeVector 1 := by
    ext j
    simp [onlyTime,timeVector,EuclideanSpace.single]
  simp_rw [h]
  exact ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).continuous.comp (continuous_apply i)).smul continuous_const

private theorem onlySpace_cont {n : ℕ} : Continuous (onlySpace : Tuples n→Tuples n) :=
  continuous_id.sub onlyTime_cont

private theorem onlyTime_zero {n : ℕ} (X : Tuples n) (hX : ∀ i,X i 0=0) : onlyTime X=0 := by
  funext i
  simp [onlyTime,hX,timeVector,EuclideanSpace.single]

private def clock {n : ℕ} (σ : Equiv.Perm (Fin n)) : Tuples n :=
  fun i=>timeVector ((σ.symm i).val:ℝ)

private def perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Tuples n≃L[ℝ]Tuples n :=
  orderedChart n (LinearIsometryEquiv.refl ℝ _) σ

private theorem perm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Tuples n) (i : Fin n) :
    perm σ X i = X (σ i) := by simp [perm,orderedChart_apply]

private theorem perm_preserve {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (perm σ) := by
  let L := MeasurableEquiv.piCongrLeft (fun _ : Fin n=>Euclidean4) σ.symm
  have e : (perm σ : Tuples n→Tuples n)=L := by
    funext X i
    rw [perm_apply]
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin n=>Euclidean4) σ.symm X (σ i)
    simpa [L] using h.symm
  rw [e]
  exact volume_measurePreserving_piCongrLeft (fun _:Fin n=>Euclidean4) σ.symm

private def pointLine {n : ℕ} (σ : Equiv.Perm (Fin n)) (e s : ℝ) (X : Tuples n) : Tuples n :=
  onlySpace X+e • clock σ+s • onlyTime X

private theorem pointLine_time {n : ℕ} (σ : Equiv.Perm (Fin n)) (e s : ℝ) (X : Tuples n) (i : Fin n) :
    perm σ (pointLine σ e s X) i 0=e*(i.val:ℝ)+s*(perm σ X i 0) := by
  simp [pointLine,onlySpace,onlyTime,clock,perm_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]

private theorem pointLine_space {n : ℕ} (σ : Equiv.Perm (Fin n)) (e s : ℝ) (X : Tuples n)
    (i : Fin n) (j : Fin 3) :
    perm σ (pointLine σ e s X) i j.succ=perm σ X i j.succ := by
  simp [pointLine,onlySpace,onlyTime,clock,perm_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
    timeVector,EuclideanSpace.single]

private theorem pointLine_gaps {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) (e s : ℝ) (X : Tuples (k+1)) :
    relativeTimes (perm σ (pointLine σ e s X))=(fun i=>e+s*relativeTimes (perm σ X) i) ∧
      spaceGaps (perm σ (pointLine σ e s X))=spaceGaps (perm σ X) := by
  constructor
  · funext i
    simp only [relativeTimes,pointLine_time,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    ring
  · funext i
    ext j
    simp only [spaceGaps,WithLp.ofLp_toLp,pointLine_space]

private theorem pointLine_eq {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) (e s : ℝ)
    (c X : Tuples (k+1)) :
    pointLine σ e s X=c+(onlySpace X-c+e • clock σ)+s • onlyTime X := by
  unfold pointLine
  abel

private theorem small_line_matches {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {k : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (τ : Equiv.Perm (Fin (k+1))) (hR : LinearMap.det R.toLinearMap=1)
    (c : Tuples (k+1)) (p : FormalMultilinearSeries ℝ (Tuples (k+1)) ℂ) {r : ℝ≥0∞}
    (hG : HasFPowerSeriesOnBall (chartDensity h (Nat.succ_pos k) R τ) p c r)
    (ρ : ℝ) (hρ : Metric.ball c ρ⊆chartDomain R τ)
    (δ : ℝ≥0) (hδ : (↑(4*δ):ℝ≥0∞)<r) (hδρ : (3:ℝ)*(δ:ℝ)<ρ)
    (σ : Equiv.Perm (Fin (k+1))) (e : ℝ) (he : 0<e) (X : Tuples (k+1))
    (ha : ‖onlySpace X-c+e • clock σ‖≤δ) (hb : ‖onlyTime X‖≤δ) :
    lineExtension p (onlySpace X-c+e • clock σ) (onlyTime X) (-I)=
      K.eval k (fun i=>(e:ℂ)-I*timeGaps (perm σ X) i) (spaceGaps (perm σ X)) := by
  have H := polarized_line_matches_regulated_value h K hTrace hG
    (onlySpace X-c+e • clock σ) (onlyTime X) δ hδ ha hb e he
    (relativeTimes (perm σ X)) (spaceGaps (perm σ X))
  have hReal (s : ℝ) (hs : |s|<2) (hPos : ∀ i,0<e+s*relativeTimes (perm σ X) i) :
      chartDensity h (Nat.succ_pos k) R τ (c+(onlySpace X-c+e • clock σ)+s • onlyTime X)=
        actualRealSchwinger h.analyticInput (fun i=>e+s*relativeTimes (perm σ X) i) (spaceGaps (perm σ X)) := by
    let Y := pointLine σ e s X
    rw [←pointLine_eq]
    have h₁ : Y∈chartDomain R τ := by
      apply hρ
      rw [Metric.mem_ball,dist_eq_norm,show Y-c=onlySpace X-c+e • clock σ+s • onlyTime X from by
        dsimp [Y]
        rw [pointLine_eq σ e s c X]
        abel]
      apply (norm_add_le _ _).trans_lt
      rw [norm_smul,Real.norm_eq_abs]
      have he := mul_le_mul hs.le hb (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
      linarith
    have h₂ : Y∈chartDomain (LinearIsometryEquiv.refl ℝ Euclidean4) σ := by
      change StrictMono (fun i=>perm σ Y i 0)
      apply (chronological_iff_positive_relativeTimes (perm σ Y)).2
      rw [(pointLine_gaps σ e s X).1]
      exact hPos
    rw [chartDensities_eqOn h R (LinearIsometryEquiv.refl ℝ _) τ σ hR (by simp) ⟨h₁,h₂⟩]
    unfold chartDensity
    change correctedPhysicalDensity h.analyticInput (Nat.succ_pos k) (perm σ Y)=_
    rw [physicalDensity_eq_real_schwinger,(pointLine_gaps σ e s X).1,(pointLine_gaps σ e s X).2]
  simpa only [relativeTimes,timeGaps] using H hReal

/-- At a real simultaneous point with pairwise distinct spatial
positions, all permuted true Minkowski boundaries agree on a
neighborhood of the point, in the original full Schwartz tests.
No distribution value at spectator coincidences is presumed. -/
theorem actual_equal_time_local_symmetry {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {W : ScalarFamily}
    (hW : ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f)))
    {k : ℕ} (c : Tuples (k+1)) (hc : ∀ i,c i 0=0) (hC : Function.Injective c) :
    ∃ U : Set (Tuples (k+1)), IsOpen U ∧ c∈U ∧
      ∀ (σ : Equiv.Perm (Fin (k+1))) (f : Test (k+1)), tsupport (f : Tuples (k+1)→ℂ)⊆U →
        W (k+1) (fun _=>PUnit.unit) (permutationTest (k+1) σ f)=W (k+1) (fun _=>PUnit.unit) f := by
  obtain ⟨R,τ,hR,hOrd⟩ := exists_ordered_proper_chart c hC
  have hIn : c∈chartDomain R τ := by
    simpa only [chartDomain,mem_setOf_eq,orderedChart_apply] using hOrd
  let G := chartDensity h (Nat.succ_pos k) R τ
  obtain ⟨p,r,hG⟩ := chartDensity_analytic h (Nat.succ_pos k) R τ c hIn
  obtain ⟨ρ,hρ,hρC⟩ := Metric.isOpen_iff.mp (chartDomain_isOpen R τ) c hIn
  let Rho : ℝ≥0 := ⟨ρ,hρ.le⟩
  obtain ⟨s,hs,hsB⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (show 0<min r (↑Rho:ℝ≥0∞) from lt_min hG.r_pos (by exact_mod_cast hρ))
  have hsR : (s:ℝ)<ρ := by exact_mod_cast (hsB.trans_le (min_le_right _ _))
  let δ : ℝ≥0 := s/8
  have hsP : 0<s := by exact_mod_cast hs
  have hδP : 0<δ := div_pos hsP (by norm_num)
  have hδ : (↑(4*δ):ℝ≥0∞)<r := by
    apply lt_of_le_of_lt _ (hsB.trans_le (min_le_left _ _))
    exact_mod_cast (by dsimp [δ]; linarith : (4:ℝ)*(δ:ℝ)≤(s:ℝ))
  have hδρ : (3:ℝ)*(δ:ℝ)<ρ := by dsimp [δ]; linarith
  let U : Set (Tuples (k+1)) := {X|‖onlySpace X-c‖<(δ:ℝ)/2 ∧ ‖onlyTime X‖<(δ:ℝ)/2}
  have hU : IsOpen U :=
    (isOpen_lt ((onlySpace_cont.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt onlyTime_cont.norm continuous_const)
  have hcU : c∈U := by
    dsimp [U,onlySpace]
    rw [onlyTime_zero c hc]
    simp [(by exact_mod_cast hδP : (0:ℝ)<δ)]
  refine ⟨U,hU,hcU,?_⟩
  intro σ f hf
  let Q₀ (X : Tuples (k+1)) := lineExtension p (onlySpace X-c) (onlyTime X) (-I)
  have hCommon (π : Equiv.Perm (Fin (k+1))) :
      W (k+1) (fun _=>PUnit.unit) (permutationTest (k+1) π f)=∫ X,Q₀ X*f X := by
    let P := perm π
    let D (e : ℝ) (X : Tuples (k+1)) :=
      K.eval k (fun i=>(e:ℂ)-I*timeGaps (P X) i) (spaceGaps (P X))*f X
    let E (e : ℝ) (X : Tuples (k+1)) :=
      lineExtension p (onlySpace X-c+e • clock π) (onlyTime X) (-I)*f X
    let ε : ℝ := (δ:ℝ)/(2*(‖clock π‖+1))
    have hε : 0<ε := div_pos (by exact_mod_cast hδP) (by positivity)
    have hSmall : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e ∧ e<ε := by
      have h1 : ∀ᶠ e : ℝ in 𝓝[>] 0,0<e := self_mem_nhdsWithin
      have h2 : ∀ᶠ e : ℝ in 𝓝[>] 0,e<ε :=
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0) (Iio_mem_nhds hε)
      exact h1.and h2
    have hB (X : Tuples (k+1)) (hX : X∈U) : ‖onlyTime X‖≤δ := by
      have h0 : ‖onlyTime X‖<(δ:ℝ)/2 := hX.2
      linarith [δ.property]
    have hA (e : ℝ) (he : 0<e) (he' : e<ε) (X : Tuples (k+1)) (hX : X∈U) :
        ‖onlySpace X-c+e • clock π‖≤δ := by
      have hNorm := norm_add_le (onlySpace X-c) (e • clock π)
      rw [norm_smul,Real.norm_of_nonneg he.le] at hNorm
      have eH := (lt_div_iff₀ (by positivity : 0<2*(‖clock π‖+1))).1 he'
      have hx : ‖onlySpace X-c‖<(δ:ℝ)/2 := hX.1
      nlinarith
    have hIdent : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ X,D e X=E e X := by
      filter_upwards [hSmall] with e he X
      by_cases hX : X∈tsupport (f : Tuples (k+1)→ℂ)
      · have hXU := hf hX
        have heq := small_line_matches h K hTrace R τ hR c p hG ρ hρC δ hδ hδρ π e he.1 X
          (hA e he.1 he.2 X hXU) (hB X hXU)
        simp only [D,E,P,heq]
      · simp [D,E,image_eq_zero_of_notMem_tsupport hX]
    have hDiag : Tendsto (fun e : ℝ => fun _ : Fin k=>e) (𝓝[>] 0)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_pi_nhds.2 fun _=>nhdsWithin_le_nhds,?_⟩
      filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with e he
      exact fun _=>he
    have hVol : MeasurePreserving P := perm_preserve π
    have hW' : Tendsto (fun e : ℝ =>∫ X,D e X) (𝓝[>] 0)
        (𝓝 (W (k+1) (fun _=>PUnit.unit) (permutationTest (k+1) π f))) := by
      apply ((hW k (permutationTest (k+1) π f)).comp hDiag).congr
      intro e
      let H (Y : Tuples (k+1)) :=
        K.eval k (fun i=>(e:ℂ)-I*timeGaps Y i) (spaceGaps Y)*permutationTest (k+1) π f Y
      change (∫ X,H X)=∫ X,D e X
      rw [←hVol.integral_comp P.toHomeomorph.measurableEmbedding H]
      apply integral_congr_ae
      exact Eventually.of_forall fun X=>by simp [H,D,P,perm_apply,permutationTest_apply]
    have hExtDom (e : ℝ) (he : 0<e) (he' : e<ε) (X : Tuples (k+1)) :
        ‖E e X‖≤(∑' j, ‖p j‖*((4:ℝ)*(δ:ℝ))^j)*‖f X‖ := by
      by_cases hX : X∈tsupport (f : Tuples (k+1)→ℂ)
      · unfold E
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (lineExtension_norm_le p δ (hδ.trans_le hG.r_le) _ _ _
            (hA e he he' X (hf hX)) (hB X (hf hX)) (by simp)) (norm_nonneg _)
      · simp [E,image_eq_zero_of_notMem_tsupport hX]
    have hMeas (e : ℝ) (he : 0<e) : AEStronglyMeasurable (D e) := by
      have hD : Continuous (D e) := by
        have ht : Continuous (fun X : Tuples (k+1)=>fun i : Fin k=>(e:ℂ)-I*timeGaps (P X) i) := by
          apply continuous_pi
          intro i
          unfold timeGaps
          have hTx (j : Fin (k+1)) : Continuous (fun X : Tuples (k+1)=>P X j 0) :=
            (EuclideanSpace.proj (0:Fin 4)).continuous.comp ((continuous_apply j).comp P.continuous)
          exact continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp
            ((hTx _).sub (hTx _))))
        have hs : Continuous (spaceGaps : Tuples (k+1)→Fin k→SpatialGap) := by
          apply continuous_pi
          intro i
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
          exact continuous_pi (fun j=>
            ((EuclideanSpace.proj j.succ).continuous.comp (continuous_apply i.succ)).sub
            ((EuclideanSpace.proj j.succ).continuous.comp (continuous_apply i.castSucc)))
        apply Continuous.mul _ f.continuous
        apply continuousOn_univ.1
        refine (K.joint_cont k).comp (ht.prodMk (hs.comp P.continuous)).continuousOn ?_
        exact fun X _=>⟨fun i=>by simp [timeGaps,Complex.mul_re,he],mem_univ _⟩
      exact hD.aestronglyMeasurable
    have hEach (X : Tuples (k+1)) : Tendsto (fun e : ℝ=>E e X) (𝓝[>] 0) (𝓝 (Q₀ X*f X)) := by
      by_cases hX : X∈tsupport (f : Tuples (k+1)→ℂ)
      · let d (e : ℝ) := ((onlySpace X-c+e • clock π,onlyTime X),(-I:ℂ))
        let B : Set ((Tuples (k + 1) × Tuples (k + 1)) × ℂ) := ((Metric.closedBall (0 : Tuples (k+1)) (δ:ℝ) ×ˢ Metric.closedBall (0 : Tuples (k+1)) (δ:ℝ))×ˢ
          Metric.closedBall (0:ℂ) 2)
        have hC : ContinuousOn (fun w : (Tuples (k + 1) × Tuples (k + 1)) × ℂ =>lineExtension p w.1.1 w.1.2 w.2) B :=
          (lineExtension_cont_hol p δ (hδ.trans_le hG.r_le)).1
        have hD : Continuous d :=
          (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const |>.prodMk continuous_const
        have hD0 : d 0∈B := by
          refine ⟨⟨?_,?_⟩,?_⟩
          · have e := (hf hX).1
            simpa [d,Metric.mem_closedBall,dist_zero_right] using (show ‖onlySpace X-c‖≤(δ:ℝ) by linarith [δ.property])
          · simpa [d,Metric.mem_closedBall,dist_zero_right] using hB X (hf hX)
          · simp [d,Metric.mem_closedBall,dist_zero_right]
        have ho : Tendsto d (𝓝[>] (0:ℝ)) (𝓝[B] (d 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(hD.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
          filter_upwards [hSmall] with e he
          refine ⟨⟨?_,?_⟩,hD0.2⟩
          · simpa [d,Metric.mem_closedBall,dist_zero_right] using hA e he.1 he.2 X (hf hX)
          · exact hD0.1.2
        simpa only [E,Q₀,d,Function.comp_def,zero_smul,add_zero] using
          ((hC (d 0) hD0).tendsto.comp ho).mul (tendsto_const_nhds (x:=f X))
      · simp [E,Q₀,image_eq_zero_of_notMem_tsupport hX,tendsto_const_nhds]
    let M := ∑' j, ‖p j‖*((4:ℝ)*(δ:ℝ))^j
    have heInt : Tendsto (fun e : ℝ=>∫ X,E e X) (𝓝[>] 0) (𝓝 (∫ X,Q₀ X*f X)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun X=>M*‖f X‖)
      · filter_upwards [hSmall,hIdent] with e he hh
        exact (hMeas e he.1).congr (Eventually.of_forall hh)
      · filter_upwards [hSmall] with e he
        exact Eventually.of_forall (hExtDom e he.1 he.2)
      · have hSub : tsupport (f : Tuples (k+1)→ℂ) ⊆ Metric.closedBall c (δ:ℝ) := by
          intro X hX
          rw [Metric.mem_closedBall,dist_eq_norm]
          calc
            ‖X-c‖ = ‖(onlySpace X-c)+onlyTime X‖ := by congr 1; dsimp [onlySpace]; abel
            _ ≤ ‖onlySpace X-c‖+‖onlyTime X‖ := norm_add_le _ _
            _ ≤ (δ:ℝ) := by have h0 := hf hX; change ‖onlySpace X-c‖<(δ:ℝ)/2 ∧ ‖onlyTime X‖<(δ:ℝ)/2 at h0; linarith [h0.1,h0.2]
        have hComp := (isCompact_closedBall c (δ:ℝ)).of_isClosed_subset (isClosed_tsupport _) hSub
        exact (f.continuous.integrable_of_hasCompactSupport hComp).norm.const_mul M
      · exact Eventually.of_forall hEach
    exact tendsto_nhds_unique (hW'.congr' (hIdent.mono (fun e he=>integral_congr_ae (Eventually.of_forall he)))) heInt
  rw [hCommon σ]
  have he : permutationTest (k+1) (Equiv.refl _) f=f := by ext X; simp
  simpa only [he] using (hCommon (Equiv.refl _)).symm

end OSWActualEqualTimeSymmetry
