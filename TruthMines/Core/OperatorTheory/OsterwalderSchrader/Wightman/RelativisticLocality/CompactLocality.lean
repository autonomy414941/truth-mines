module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.RegulatorIntegral

/-! # Local commutativity on compact directed spacelike supports

At fixed positive heights of the other gaps, slide the adjacent pair
to its common seam by opposite small imaginary boosts. The difference
of the original tested boundary coefficients then tends to zero. A
diagonal choice makes all positive heights tend to zero simultaneously,
so the known independent-height Fourier--Laplace boundary is exactly
the distribution compared, on both sides.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory
open scoped Topology BigOperators SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

attribute [local instance] absolute_volume_haar

private theorem native_absolute {T : TimeTubeFamily} {U : DistributionFamily}
    (hTube : ForwardTubeRealization T U) {k : ℕ} (s : Fin k→ℝ)
    (hs : ∀ i,0<s i) (X : Tuples (k+1)) :
    relativisticTubeValue U k (nativeSliceGaps k s (gapIncrement X))=
      T.eval k (fun i=>(s i:ℂ)-I*timeGaps X i) (spaceGaps X) := by
  rw [gapIncrement_time_space,hTube.native k _ hs]
  congr 1

private theorem swap_integral {k : ℕ} (j : Fin k) (G : Tuples (k+1)→ℂ) (f : Test (k+1)) :
    (∫ X : Tuples (k+1),G X*permutationTest _ (Equiv.swap j.castSucc j.succ) f X)=
      ∫ X : Tuples (k+1),G (swapSlots j X)*f X := by
  let p := Equiv.swap j.castSucc j.succ
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (k+1)=>Euclidean4) p
  have hE : MeasurePreserving E :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (k+1)=>Euclidean4) p
  have he (X : Tuples (k+1)) : E X=swapSlots j X := by
    funext i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _ : Fin (k+1)=>Euclidean4) p X (p.symm i)
    simpa [p,E,swapSlots] using hh
  rw [←hE.integral_comp' (fun X=>G X*permutationTest _ p f X)]
  apply integral_congr_ae
  filter_upwards with x
  rw [he,permutationTest_apply]
  simp [p,swapSlots]

private theorem seam_difference_limit {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U)
    {k : ℕ} (j : Fin k) (u : SpatialGap) (hu : inner ℝ u u=1)
    (f : Test (k+1)) (hc : HasCompactSupport (f : Tuples (k+1)→ℂ))
    (hDir : ∀ X∈tsupport (f : Tuples (k+1)→ℂ),directedSpacelike u (gapIncrement X j))
    (b : ℝ) (hb : 0<b) :
    Tendsto (fun e=>absolutePair T k (localHeights j b e) f-
      absolutePair T k (localHeights j b e) (permutationTest _ (Equiv.swap j.castSucc j.succ) f))
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) := by
  let K := tsupport (f : Tuples (k+1)→ℂ)
  let R := gapIncrement (k:=k)
  let Q := fun X=>swapRelative j (R X)
  obtain ⟨B,hB,hBound⟩ := compact_gap_bound u j hc
  obtain ⟨θ,hθ,hθb,hSmall,hSin,hSinCos⟩ := small_angle hb hB
  let H := relativisticTubeValue U k
  let A (w : ℝ×Tuples (k+1)) := boostGaps u ((θ:ℂ)*I) (nativeSliceGaps k (localHeights j b w.1) (R w.2))
  let C (w : ℝ×Tuples (k+1)) := boostGaps u (((-θ:ℝ):ℂ)*I) (nativeSliceGaps k (localHeights j b w.1) (Q w.2))
  have hDirQ (X : Tuples (k+1)) (hX : X∈K) :
      abs (Q X j 0)<(-1)*inner ℝ u (spatialPart (Q X j)) := by
    have hh := hDir X hX
    have he : Q X j= -R X j := by simp [Q,swapRelative]
    rw [he]
    have hSp : spatialPart (-R X j)= -spatialPart (R X j) := by ext i; rfl
    rw [hSp,inner_neg_right,neg_one_mul,neg_neg,PiLp.neg_apply,abs_neg]
    exact hh
  have hArcA (e : ℝ) (he : 0≤e) (X : Tuples (k+1)) (hX : X∈K)
      (t : ℝ) (ht' : t∈Icc 0 θ) (hstrict : 0<e ∨ 0<t) :
      boostGaps u ((t:ℂ)*I) (nativeSliceGaps k (localHeights j b e) (R X))∈forwardTube k := by
    simpa only [one_mul] using boostedNative_arc_mem u hu j (R X)
      (σ:=1) (Or.inl rfl) hb he hθb ht' hSmall hB.le (fun i _=>(hBound X hX i).1)
      (by simpa only [one_mul,directedSpacelike] using hDir X hX) hstrict
  have hArcC (e : ℝ) (he : 0≤e) (X : Tuples (k+1)) (hX : X∈K)
      (t : ℝ) (ht' : t∈Icc 0 θ) (hstrict : 0<e ∨ 0<t) :
      boostGaps u (((-t:ℝ):ℂ)*I) (nativeSliceGaps k (localHeights j b e) (Q X))∈forwardTube k := by
    simpa only [neg_one_mul] using boostedNative_arc_mem u hu j (Q X)
      (σ:=-1) (Or.inr rfl) hb he hθb ht' hSmall hB.le (fun i _=>(hBound X hX i).2)
      (hDirQ X hX) hstrict
  have hA : Continuous A := (boostGapsCLM k u ((θ:ℂ)*I)).continuous.comp
    ((continuous_nativeSlice k).comp (((continuous_localHeights j b).comp continuous_fst).prodMk
      ((gapIncrement_continuous k).comp continuous_snd)))
  have hC : Continuous C := (boostGapsCLM k u (((-θ:ℝ):ℂ)*I)).continuous.comp
    ((continuous_nativeSlice k).comp (((continuous_localHeights j b).comp continuous_fst).prodMk
      (((swapRelative_continuous j).comp (gapIncrement_continuous k)).comp continuous_snd)))
  have hDomA (e : ℝ) (he : e∈Icc (0:ℝ) 1) (X : Tuples (k+1)) (hX : X∈K) :
      A (e,X)∈forwardTube k := hArcA e he.1 X hX θ ⟨hθ.le,le_rfl⟩ (Or.inr hθ)
  have hDomC (e : ℝ) (he : e∈Icc (0:ℝ) 1) (X : Tuples (k+1)) (hX : X∈K) :
      C (e,X)∈forwardTube k := hArcC e he.1 X hX θ ⟨hθ.le,le_rfl⟩ (Or.inr hθ)
  have hH := (hTube.holomorphic k).continuousOn
  have hLimA := compact_rotated_integral_limit f hc (forwardTube_isOpen k) H hH A hA hDomA
  have hLimC := compact_rotated_integral_limit f hc (forwardTube_isOpen k) H hH C hC hDomC
  have hSeam : (∫ X : Tuples (k+1),H (A (0,X))*f X)=∫ X : Tuples (k+1),H (C (0,X))*f X := by
    apply integral_congr_ae
    filter_upwards with X
    by_cases hX : X∈K
    · let w := nativeSliceGaps k (localHeights j b 0) (R X)
      have hswap : swapGapsC j w=nativeSliceGaps k (localHeights j b 0) (Q X) :=
        swapGaps_native_zero j _ (by simp [localHeights]) _
      have hw : w∈crossingDomain u θ j := by
        constructor
        · exact hDomA 0 (by norm_num) X hX
        · change boostGaps u (((-θ:ℝ):ℂ)*I) (swapGapsC j w)∈forwardTube k
          rw [hswap]
          exact hDomC 0 (by norm_num) X hX
      have he := crossing_identity hS hE3 hR ht hTube u hu θ hSin hSinCos j hw
      change H (boostGaps u ((θ:ℂ)*I) w)=H (boostGaps u (((-θ:ℝ):ℂ)*I) (swapGapsC j w)) at he
      rw [hswap] at he
      exact congrArg (fun z=>z*f X) he
    · simp [image_eq_zero_of_notMem_tsupport hX]
  have hEqA (e : ℝ) (he : 0<e) :
      absolutePair T k (localHeights j b e) f=∫ X : Tuples (k+1),H (A (e,X))*f X := by
    rw [absolutePair]
    apply integral_congr_ae
    filter_upwards with X
    by_cases hX : X∈K
    · let w := nativeSliceGaps k (localHeights j b e) (R X)
      have heq := boostGaps_admissible u hu w H (hTube.holomorphic k)
        (fun L z hz=>hTube.lorentz L k z hz) θ (by
          intro t ht'
          rw [min_eq_left hθ.le,max_eq_right hθ.le] at ht'
          exact hArcA e he.le X hX t ht' (Or.inl he))
      change H (A (e,X))=H w at heq
      rw [heq]
      exact congrArg (fun z=>z*f X) (native_absolute hTube _ (localHeights_pos j hb he) X).symm
    · simp [image_eq_zero_of_notMem_tsupport hX]
  have hEqC (e : ℝ) (he : 0<e) :
      absolutePair T k (localHeights j b e) (permutationTest _ (Equiv.swap j.castSucc j.succ) f)=
        ∫ X : Tuples (k+1),H (C (e,X))*f X := by
    rw [absolutePair,swap_integral]
    apply integral_congr_ae
    filter_upwards with X
    by_cases hX : X∈K
    · let w := nativeSliceGaps k (localHeights j b e) (Q X)
      have heq := boostGaps_admissible u hu w H (hTube.holomorphic k)
        (fun L z hz=>hTube.lorentz L k z hz) (-θ) (by
          intro t ht'
          rw [min_eq_right (neg_nonpos.mpr hθ.le),max_eq_left (neg_nonpos.mpr hθ.le)] at ht'
          have h := hArcC e he.le X hX (-t) ⟨by linarith [ht'.2],by linarith [ht'.1]⟩ (Or.inl he)
          simpa only [neg_neg] using h)
      change H (C (e,X))=H w at heq
      rw [heq,show w=nativeSliceGaps k (localHeights j b e) (gapIncrement (swapSlots j X)) from by
        rw [←swapRelative_gapIncrement]]
      exact congrArg (fun z=>z*f X) (native_absolute hTube _ (localHeights_pos j hb he) (swapSlots j X)).symm
    · simp [image_eq_zero_of_notMem_tsupport hX]
  have hL := hLimA.sub hLimC
  rw [hSeam,sub_self] at hL
  apply hL.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioc (0:ℝ) 1)] with e he
  rw [hEqA e he.1,hEqC e he.1]

/-- Equality of the original full boundary distributions on every compact
Schwartz test supported in a directed adjacent spacelike wedge. -/
theorem compact_directed_locality {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U) (hU : FourierLaplaceBoundary T U)
    {k : ℕ} (j : Fin k) (u : SpatialGap) (hu : inner ℝ u u=1)
    (f : Test (k+1)) (hc : HasCompactSupport (f : Tuples (k+1)→ℂ))
    (hDir : ∀ X∈tsupport (f : Tuples (k+1)→ℂ),directedSpacelike u (gapIncrement X j)) :
    U (k+1) f=U (k+1) (permutationTest _ (Equiv.swap j.castSucc j.succ) f) := by
  let g := permutationTest _ (Equiv.swap j.castSucc j.succ) f
  let D (b e : ℝ) := absolutePair T k (localHeights j b e) f-absolutePair T k (localHeights j b e) g
  have hcl : (0:ℝ)∈closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc (by norm_num : (0:ℝ)≠1)]; simp
  letI : (𝓝[Ioc (0:ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have he (b : ℝ) (hb : 0<b) : ∃ e : ℝ,0<e ∧ e<b ∧ ‖D b e‖<b := by
    have hL : Tendsto (D b) (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) :=
      seam_difference_limit hS hE3 hR ht hTube j u hu f hc hDir b hb
    have hNorm : ∀ᶠ e in 𝓝[Ioc (0:ℝ) 1] 0,‖D b e‖<b :=
      hL.eventually (by
        filter_upwards [Metric.ball_mem_nhds (0:ℂ) hb] with y hy
        simpa only [Metric.mem_ball,dist_zero_right] using hy)
    have hSmall : ∀ᶠ e in 𝓝[Ioc (0:ℝ) 1] 0,e<b := (show ∀ᶠ x : ℝ in 𝓝 0,x<b from Iio_mem_nhds hb).filter_mono nhdsWithin_le_nhds
    have hE : ∀ᶠ e in 𝓝[Ioc (0:ℝ) 1] 0,e∈Ioc (0:ℝ) 1 := self_mem_nhdsWithin
    obtain ⟨e,he,h₁,h₂⟩ := (show ∀ᶠ e in 𝓝[Ioc (0:ℝ) 1] 0,
        e∈Ioc (0:ℝ) 1 ∧ e<b ∧ ‖D b e‖<b from
      (hE.and (hSmall.and hNorm))).exists
    exact ⟨e,he.1,h₁,h₂⟩
  choose e he₀ he₁ hD using fun n : ℕ=>he (packetRadius n) (packetRadius_pos n)
  have hE : Tendsto e atTop (𝓝 0) := squeeze_zero (fun n=>(he₀ n).le) (fun n=>(he₁ n).le) packetRadius_tendsto
  let s (n : ℕ) := localHeights j (packetRadius n) (e n)
  have hS₀ : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i=j
    · simpa [s,localHeights,hi] using hE
    · simpa [s,localHeights,hi] using packetRadius_tendsto
  have hS : Tendsto s atTop (𝓝[positiveRealCutoffs k] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hS₀,Eventually.of_forall fun n=>localHeights_pos j (packetRadius_pos n) (he₀ n)⟩
  have hL := ((hU.cutoff_limit k f).comp hS).sub ((hU.cutoff_limit k g).comp hS)
  have hZ : Tendsto (fun n : ℕ=>D (packetRadius n) (e n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hD n).le) packetRadius_tendsto
  exact sub_eq_zero.mp (tendsto_nhds_unique hL hZ)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
