module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanWard
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic Wick continuation of compactly tested chronological identities

There is a connected vertical strip containing both a nonempty real
interval and the Minkowski evaluation point. Its width is controlled
by the actual compact support of the Schwartz test; no complexification
of the spatial coordinates or formal Wick substitution is assumed.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

/-- Vertical strip used to rotate the time-dilation variable. -/
def wickStrip (d M : ℝ) : Set ℂ := {z | |z.re|<d/(2*M)}

theorem wickStrip_open (d M : ℝ) : IsOpen (wickStrip d M) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

theorem wickStrip_preconnected (d M : ℝ) : IsPreconnected (wickStrip d M) := by
  have h : wickStrip d M=Complex.reCLM ⁻¹' Ioo (-d/(2*M)) (d/(2*M)) := by
    ext z
    change |z.re| < d/(2*M) ↔ -d/(2*M)<z.re ∧ z.re<d/(2*M)
    rw [abs_lt]
    ring_nf
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).isPreconnected

theorem wickStrip_zero (d M : ℝ) (hd : 0<d) (hM : 0<M) : (0:ℂ)∈wickStrip d M := by
  change |(0:ℝ)|<d/(2*M)
  simp
  positivity

theorem wickStrip_minusI (d M : ℝ) (hd : 0<d) (hM : 0<M) : -I∈wickStrip d M := by
  change |(-I).re|<d/(2*M)
  simp
  positivity

@[expose] def wickTimes {k : ℕ} (d : ℝ) (z : ℂ) (x : AbsoluteTuple (k+1)) : Fin k→ℂ :=
  fun i=>(d:ℂ)+z*timeGaps x i

theorem wickTimes_mem {k : ℕ} {d M : ℝ} (hd : 0<d) (hM : 0<M)
    {z : ℂ} (hz : z∈wickStrip d M) {x : AbsoluteTuple (k+1)}
    (hx : ∀ i, |(timeGaps x i).re|≤M) :
    wickTimes d z x∈positiveProductTube k := by
  intro i
  change 0< (wickTimes d z x i).re
  have hZ : |z.re| * M<d/2 := by
    have h := (lt_div_iff₀ (by positivity : 0<2*M)).mp hz
    linarith
  have hB : |z.re*(timeGaps x i).re|<d/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)).trans_lt hZ
  have hI : (timeGaps x i).im=0 := by simp [timeGaps]
  unfold wickTimes
  simp only [add_re,ofReal_re,mul_re,hI,mul_zero,sub_zero]
  linarith [(abs_lt.mp hB).1]

theorem compact_gap_bound {k : ℕ} {K : Set (AbsoluteTuple (k+1))} (hK : IsCompact K) :
    ∃ M>0, ∀ x∈K, ∀ i, |(timeGaps x i).re|≤M := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  refine ⟨2*max 0 B+1,by positivity,?_⟩
  intro (x : AbsoluteTuple (k+1)) hx i
  have h1 : |x i.succ 0|≤‖x‖ :=
    (PiLp.norm_apply_le (x i.succ) 0).trans (norm_le_pi_norm x i.succ)
  have h2 : |x i.castSucc 0|≤‖x‖ :=
    (PiLp.norm_apply_le (x i.castSucc) 0).trans (norm_le_pi_norm x i.castSucc)
  change |x i.succ 0-x i.castSucc 0|≤_
  exact (abs_sub _ _).trans (by linarith [hB x hx,le_max_right 0 B])

attribute [local instance] absolute_volume_haar

private theorem timeGaps_cont (k : ℕ) :
    Continuous (timeGaps : AbsoluteTuple (k+1)→Fin k→ℂ) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : AbsoluteTuple (k+1)=>((x i.succ 0-x i.castSucc 0:ℝ):ℂ))
  exact Complex.continuous_ofReal.comp
    (((EuclideanSpace.proj 0).continuous.comp (continuous_apply i.succ)).sub
     ((EuclideanSpace.proj 0).continuous.comp (continuous_apply i.castSucc)))

private theorem spaceGaps_cont (k : ℕ) :
    Continuous (spaceGaps : AbsoluteTuple (k+1)→Fin k→SpatialGap) := by
  change Continuous (fun x=>(absoluteRead k x).2)
  exact continuous_snd.comp (absoluteRead k).continuous

private theorem wickTimes_cont (k : ℕ) (d : ℝ) :
    Continuous (fun p : ℂ×AbsoluteTuple (k+1)=>wickTimes d p.1 p.2) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_fst.mul ((continuous_apply i).comp
    ((timeGaps_cont k).comp continuous_snd)))

private theorem wickTimes_hol (k : ℕ) (d : ℝ) (x : AbsoluteTuple (k+1)) :
    Differentiable ℂ (fun z=>wickTimes d z x) := by
  apply differentiable_pi.2
  intro i
  exact (differentiable_id.mul_const (timeGaps x i)).const_add (d:ℂ)

/-- Ordinary pairing of the actual time-tube density with a full
spacetime Schwartz test at the Wick parameter. -/
@[expose] def wickPair (F : TimeTubeFamily) (k : ℕ) (d : ℝ) (z : ℂ) (f : Test (k+1)) : ℂ :=
  ∫ x, F.eval k (wickTimes d z x) (spaceGaps x)*f x

private theorem wickValue_cont (F : TimeTubeFamily) (k : ℕ) (d : ℝ)
    (U : Set (ℂ×AbsoluteTuple (k+1)))
    (hU : ∀ p∈U, wickTimes d p.1 p.2∈positiveProductTube k) :
    ContinuousOn (fun p : ℂ×AbsoluteTuple (k+1)=>F.eval k (wickTimes d p.1 p.2) (spaceGaps p.2)) U := by
  exact (F.joint_cont k).comp
    ((wickTimes_cont k d).prodMk ((spaceGaps_cont k).comp continuous_snd)).continuousOn
    (fun p hp=>⟨hU p hp,mem_univ _⟩)

private theorem wickIntegrand_cont (F : TimeTubeFamily) (k : ℕ) (d : ℝ) (z : ℂ) (f : Test (k+1))
    (h : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), wickTimes d z x∈positiveProductTube k) :
    Continuous (fun x=>F.eval k (wickTimes d z x) (spaceGaps x)*f x) := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x∈tsupport (f:AbsoluteTuple (k+1)→ℂ)
  · let p (y : AbsoluteTuple (k+1)) := (wickTimes d z y,spaceGaps y)
    have hp : Continuous p :=
      ((wickTimes_cont k d).comp (continuous_const.prodMk continuous_id)).prodMk (spaceGaps_cont k)
    have hw : ContinuousAt (fun q : (Fin k→ℂ)×(Fin k→SpatialGap)=>F.eval k q.1 q.2) (p x) :=
      (F.joint_cont k _ ⟨h x hx,mem_univ _⟩).continuousAt
        (((positiveProductTube_open k).prod isOpen_univ).mem_nhds ⟨h x hx,mem_univ _⟩)
    exact (hw.comp hp.continuousAt).mul f.continuous.continuousAt
  · have hZ : (fun y=>F.eval k (wickTimes d z y) (spaceGaps y)*f y)=ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [(isClosed_tsupport (f:AbsoluteTuple (k+1)→ℂ)).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    exact continuousAt_const.congr hZ.symm

private theorem wickUniformBound (F : TimeTubeFamily) (k : ℕ) (d M : ℝ) (hd : 0<d) (hM : 0<M)
    (K : Set (AbsoluteTuple (k+1))) (hK : IsCompact K)
    (hG : ∀ x∈K, ∀ i, |(timeGaps x i).re|≤M)
    (A : Set ℂ) (hA : IsCompact A) (hAs : A⊆wickStrip d M) :
    ∃ B≥0, ∀ z∈A, ∀ x∈K, ‖F.eval k (wickTimes d z x) (spaceGaps x)‖≤B := by
  have hcont := wickValue_cont F k d (A×ˢK) (fun p hp=>wickTimes_mem hd hM (hAs hp.1) (hG _ hp.2))
  obtain ⟨B,hB⟩ := (((hA.prod hK).image_of_continuousOn (continuous_norm.continuousOn.comp hcont
    (fun _ _=>mem_univ _)))).bddAbove
  exact ⟨max B 0,le_max_right _ _,fun z hz x hx=>(hB ⟨(z,x),⟨hz,hx⟩,rfl⟩).trans (le_max_left _ _)⟩

/-- Every compact test with the stated real-gap bound has an integrable
Wick pairing throughout the vertical strip. -/
theorem wickPair_integrable (F : TimeTubeFamily) (k : ℕ) (d M : ℝ) (hd : 0<d) (hM : 0<M)
    (f : Test (k+1)) (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ)))
    (hG : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M)
    (z : ℂ) (hz : z∈wickStrip d M) :
    Integrable (fun x=>F.eval k (wickTimes d z x) (spaceGaps x)*f x) := by
  obtain ⟨B,hB,hBd⟩ := wickUniformBound F k d M hd hM _ hf hG {z} isCompact_singleton
    (singleton_subset_iff.mpr hz)
  have hC := wickIntegrand_cont F k d z f (fun x hx=>wickTimes_mem hd hM hz (hG x hx))
  refine (f.integrable.norm.const_mul B).mono' hC.aestronglyMeasurable (Eventually.of_forall fun x=>?_)
  by_cases hx : x∈tsupport (f:AbsoluteTuple (k+1)→ℂ)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBd z (mem_singleton _) x hx) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

theorem wickPair_hol (F : TimeTubeFamily) (k : ℕ) (d M : ℝ) (hd : 0<d) (hM : 0<M)
    (f : Test (k+1)) (hf : IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ)))
    (hG : ∀ x∈tsupport (f:AbsoluteTuple (k+1)→ℂ), ∀ i, |(timeGaps x i).re|≤M) :
    DifferentiableOn ℂ (fun z=>wickPair F k d z f) (wickStrip d M) := by
  intro z hz
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((wickStrip_open d M).mem_nhds hz)
  have hA : Metric.closedBall z (r/2)⊆wickStrip d M :=
    (Metric.closedBall_subset_ball (by linarith : r/2<r)).trans hball
  obtain ⟨B,hB,hBd⟩ := wickUniformBound F k d M hd hM _ hf hG _ (isCompact_closedBall _ _) hA
  let U (w : ℂ) (x : AbsoluteTuple (k+1)) := F.eval k (wickTimes d w x) (spaceGaps x)*f x
  apply DifferentiableAt.differentiableWithinAt
  apply TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral
    (Metric.ball_mem_nhds z (show 0<r/2 by linarith)) (f:=U) (b:=fun x=>B*‖f x‖)
  · intro w hw
    exact (wickIntegrand_cont F k d w f (fun x hx=>wickTimes_mem hd hM
      (hA (Metric.ball_subset_closedBall hw)) (hG x hx))).aestronglyMeasurable
  · exact f.integrable.norm.const_mul B
  · apply Eventually.of_forall
    intro x w hw
    by_cases hx : x∈tsupport (f:AbsoluteTuple (k+1)→ℂ)
    · have ht := wickTimes_mem hd hM (hA (Metric.ball_subset_closedBall hw)) (hG x hx)
      have hD := ((F.time_hol k (spaceGaps x) _ ht).differentiableAt
        ((positiveProductTube_open _).mem_nhds ht)).comp w ((wickTimes_hol k d x) w)
      exact ⟨hD.mul_const (f x),by
        unfold U
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hBd w (Metric.ball_subset_closedBall hw) x hx) (norm_nonneg _)⟩
    · have hx0 : f x=0 := image_eq_zero_of_notMem_tsupport hx
      simp [U,hx0,differentiableAt_const]

/-- Identity principle from actual real dilations to the negative
imaginary Wick evaluation, not an assumption about the boundary. -/
theorem wickLine_identity {d M : ℝ} (hd : 0<d) (hM : 0<M) {G : ℂ→ℂ}
    (hG : DifferentiableOn ℂ G (wickStrip d M))
    (hz : ∀ r : ℝ, r≠0 → (r:ℂ)∈wickStrip d M → G r=0) :
    G (-I)=0 := by
  have hT : Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using hr
  have hsmall : ∀ᶠ r : ℝ in 𝓝[≠] (0:ℝ), (r:ℂ)∈wickStrip d M :=
    (tendsto_nhds_of_tendsto_nhdsWithin hT).eventually
      ((wickStrip_open d M).mem_nhds (wickStrip_zero d M hd hM))
  have he : ∀ᶠ r : ℝ in 𝓝[≠] (0:ℝ), G (r:ℂ)=0 := by
    filter_upwards [hsmall,self_mem_nhdsWithin] with r hr hn
    exact hz r (by simpa using hn) hr
  have hF : ∃ᶠ z : ℂ in 𝓝[≠] 0,G z=0 := hT.frequently (p:=fun z=>G z=0) he.frequently
  exact (hG.analyticOnNhd (wickStrip_open _ _)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (wickStrip_preconnected _ _) (wickStrip_zero _ _ hd hM) hF (wickStrip_minusI _ _ hd hM)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
