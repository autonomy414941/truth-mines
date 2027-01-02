/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
import Mathlib.Tactic
import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich

/-! # Compact-test passage of the real traceless second derivative

The actual operator ∂₀²−∂₁² is formally self-adjoint on compactly
supported smooth tests. Local L¹ convergence of the values and of
this operator suffices for the weak identity; when the given limit
is smooth and the source continuous, the distributional fundamental
lemma yields pointwise equality. No second-derivative convergence is
assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def tracelessSecond (q:Plane→ℝ)(z:Plane):ℝ :=
  partialDeriv 0 (partialDeriv 0 q) z-partialDeriv 1 (partialDeriv 1 q) z

private theorem tracelessSecond_contDiffAt {q:Plane→ℝ}{z:Plane}
    (hq:ContDiffAt ℝ ∞ q z):ContDiffAt ℝ ∞ (tracelessSecond q) z:=by
  have H {f:Plane→ℝ}(hf:ContDiffAt ℝ ∞ f z)(i:Fin 2):
      ContDiffAt ℝ ∞ (partialDeriv i f) z:=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact (H (H hq 0) 0).sub (H (H hq 1) 1)

private theorem tracelessSecond_germ {q v:Plane→ℝ}{z:Plane}(h:q=ᶠ[𝓝 z]v):
    tracelessSecond q z=tracelessSecond v z:=by
  have H(i:Fin 2):partialDeriv i q=ᶠ[𝓝 z]partialDeriv i v:=
    h.eventuallyEq_nhds.mono fun x hx=>by unfold partialDeriv;rw [hx.fderiv_eq]
  have E(i:Fin 2):partialDeriv i (partialDeriv i q) z=partialDeriv i (partialDeriv i v) z:=by
    change (fderiv ℝ (partialDeriv i q) z) (stdBasis i)=
      (fderiv ℝ (partialDeriv i v) z) (stdBasis i)
    rw [(H i).fderiv_eq]
  unfold tracelessSecond
  rw [E 0,E 1]

private theorem tracelessSecond_test {U:Set Plane}{φ:Plane→ℝ}
    (hφ:IsSmoothTestOn U φ):IsSmoothTestOn U (tracelessSecond φ):=by
  have h0: IsSmoothTestOn U (partialDeriv 0 (partialDeriv 0 φ)):=
    (hφ.partialDeriv_test 0).partialDeriv_test 0
  have h1: IsSmoothTestOn U (partialDeriv 1 (partialDeriv 1 φ)):=
    (hφ.partialDeriv_test 1).partialDeriv_test 1
  have hsub:tsupport (tracelessSecond φ)⊆tsupport φ:=by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    have E(i:Fin 2):partialDeriv i (partialDeriv i φ) x=0:=
      image_eq_zero_of_notMem_tsupport (fun h=>hn
        (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ i
          (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport (partialDeriv i φ) i h)))
    exact hx (by simp [tracelessSecond,E])
  exact ⟨h0.1.sub h1.1,hφ.2.1.of_isClosed_subset isClosed_closure hsub,hsub.trans hφ.2.2⟩

private theorem tracelessSecond_support {φ:Plane→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ):tsupport (tracelessSecond φ)⊆tsupport φ:=
  (tracelessSecond_test (U:=tsupport φ) ⟨hφ,hc,Subset.rfl⟩).2.2

/-- The true twice-integrated real traceless Hessian identity. -/
theorem tracelessSecond_green {U:Set Plane}{q φ:Plane→ℝ}
    (hq:ContDiff ℝ ∞ q)(hφ:IsSmoothTestOn U φ):
    (∫z,q z*tracelessSecond φ z)=∫z,tracelessSecond q z*φ z:=by
  have hi (i:Fin 2):
      (∫z,q z*partialDeriv i (partialDeriv i φ) z)=
        ∫z,partialDeriv i (partialDeriv i q) z*φ z:=by
    have ht:IsC1TestOn U (partialDeriv i φ):=
      ⟨(hφ.partialDeriv_test i).contDiff_one,(hφ.partialDeriv_test i).2.1,
        (hφ.partialDeriv_test i).2.2⟩
    have hφ1:IsC1TestOn U φ:=⟨hφ.contDiff_one,hφ.2.1,hφ.2.2⟩
    have he:(∫z,q z*partialDeriv i (partialDeriv i φ) z)=
        -(∫z,partialDeriv i q z*partialDeriv i φ z):=
      ht.integral_mul_fderiv (μ:=volume) (hq.of_le (by simp)) (stdBasis i)
    have hh:(∫z,partialDeriv i q z*partialDeriv i φ z)=
        -(∫z,partialDeriv i (partialDeriv i q) z*φ z):=
      hφ1.integral_mul_fderiv (μ:=volume) ((partialDeriv_smooth hq i).of_le (by simp)) (stdBasis i)
    rw [he,hh,neg_neg]
  have gI(i:Fin 2):Integrable (fun z=>q z*partialDeriv i (partialDeriv i φ) z) volume:=
    (hq.continuous.mul ((hφ.partialDeriv_test i).partialDeriv_test i).continuous).integrable_of_hasCompactSupport
      ((hφ.partialDeriv_test i).partialDeriv_test i).2.1.mul_left
  have qI(i:Fin 2):Integrable (fun z=>partialDeriv i (partialDeriv i q) z*φ z) volume:=
    ((partialDeriv_smooth (partialDeriv_smooth hq i) i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hφ.2.1.mul_left
  simp only [tracelessSecond,mul_sub,sub_mul]
  rw [integral_sub (gI 0) (gI 1),integral_sub (qI 0) (qI 1),hi 0,hi 1]


/-- The actual mixed second partial in the fixed Euclidean coordinates. -/
def mixedSecond (q:Plane→ℝ)(z:Plane):ℝ :=
  partialDeriv 0 (partialDeriv 1 q) z

private def selectedSecond (mixed:Bool)(q:Plane→ℝ)(z:Plane):ℝ :=
  if mixed then mixedSecond q z else tracelessSecond q z

private theorem selectedSecond_contDiffAt (mixed:Bool) {q:Plane→ℝ}{z:Plane}
    (hq:ContDiffAt ℝ ∞ q z):ContDiffAt ℝ ∞ (selectedSecond mixed q) z:=by
  cases mixed
  · exact tracelessSecond_contDiffAt hq
  · have H {f:Plane→ℝ}(hf:ContDiffAt ℝ ∞ f z)(i:Fin 2):
        ContDiffAt ℝ ∞ (partialDeriv i f) z:=
      (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact H (H hq 1) 0

private theorem selectedSecond_germ (mixed:Bool) {q v:Plane→ℝ}{z:Plane}(h:q=ᶠ[𝓝 z]v):
    selectedSecond mixed q z=selectedSecond mixed v z:=by
  cases mixed
  · exact tracelessSecond_germ h
  · have H:partialDeriv 1 q=ᶠ[𝓝 z]partialDeriv 1 v:=
      h.eventuallyEq_nhds.mono fun x hx=>by unfold partialDeriv;rw [hx.fderiv_eq]
    change (fderiv ℝ (partialDeriv 1 q) z) (stdBasis 0)=
      (fderiv ℝ (partialDeriv 1 v) z) (stdBasis 0)
    rw [H.fderiv_eq]

private theorem selectedSecond_test (mixed:Bool) {U:Set Plane}{φ:Plane→ℝ}
    (hφ:IsSmoothTestOn U φ):IsSmoothTestOn U (selectedSecond mixed φ):=by
  cases mixed
  · exact tracelessSecond_test hφ
  · exact (hφ.partialDeriv_test 1).partialDeriv_test 0

private theorem selectedSecond_support (mixed:Bool) {φ:Plane→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ):tsupport (selectedSecond mixed φ)⊆tsupport φ:=
  (selectedSecond_test mixed (U:=tsupport φ) ⟨hφ,hc,Subset.rfl⟩).2.2

/-- Genuine self-adjointness of the mixed derivative on compact tests.
The order of the two derivatives is reversed by integration by parts
and restored by smooth Hessian symmetry. -/
theorem mixedSecond_green {U:Set Plane}{q φ:Plane→ℝ}
    (hq:ContDiff ℝ ∞ q)(hφ:IsSmoothTestOn U φ):
    (∫z,q z*mixedSecond φ z)=∫z,mixedSecond q z*φ z:=by
  have ht:IsC1TestOn U (partialDeriv 1 φ):=
    ⟨(hφ.partialDeriv_test 1).contDiff_one,(hφ.partialDeriv_test 1).2.1,
      (hφ.partialDeriv_test 1).2.2⟩
  have hφ1:IsC1TestOn U φ:=⟨hφ.contDiff_one,hφ.2.1,hφ.2.2⟩
  have he:(∫z,q z*partialDeriv 0 (partialDeriv 1 φ) z)=
      -(∫z,partialDeriv 0 q z*partialDeriv 1 φ z):=
    ht.integral_mul_fderiv (μ:=volume) (hq.of_le (by simp)) (stdBasis 0)
  have hh:(∫z,partialDeriv 0 q z*partialDeriv 1 φ z)=
      -(∫z,partialDeriv 1 (partialDeriv 0 q) z*φ z):=
    hφ1.integral_mul_fderiv (μ:=volume) ((partialDeriv_smooth hq 0).of_le (by simp)) (stdBasis 1)
  unfold mixedSecond
  rw [he,hh,neg_neg]
  congr 1
  funext z
  rw [partialDeriv_comm_of_smooth hq 1 0 z]

private theorem selectedSecond_green (mixed:Bool) {U:Set Plane}{q φ:Plane→ℝ}
    (hq:ContDiff ℝ ∞ q)(hφ:IsSmoothTestOn U φ):
    (∫z,q z*selectedSecond mixed φ z)=∫z,selectedSecond mixed q z*φ z:=by
  cases mixed
  · exact tracelessSecond_green hq hφ
  · exact mixedSecond_green hq hφ

private theorem selectedSecond_green_open (mixed:Bool) {U:Set Plane}(hU:IsOpen U)
    {q φ:Plane→ℝ}(hq:∀z∈U,ContDiffAt ℝ ∞ q z)(hφ:IsSmoothTestOn U φ):
    (∫z,q z*selectedSecond mixed φ z)=∫z,selectedSecond mixed q z*φ z:=by
  let K:=tsupport φ
  obtain ⟨w,hw,_,he⟩:=exists_compact_smooth_extension hφ.2.1 hU hφ.2.2 hq
  have E(z:Plane):q z*selectedSecond mixed φ z=w z*selectedSecond mixed φ z:=by
    by_cases hz:z∈K
    · rw [(he z hz).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (selectedSecond_support mixed hφ.1 hφ.2.1 h)),
        mul_zero,mul_zero]
  have F(z:Plane):selectedSecond mixed q z*φ z=selectedSecond mixed w z*φ z:=by
    by_cases hz:z∈K
    · rw [selectedSecond_germ mixed (he z hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  rw [integral_congr_ae (Eventually.of_forall E),integral_congr_ae (Eventually.of_forall F)]
  exact selectedSecond_green mixed hw hφ

/-- Genuine weak traceless equation under local value and source L¹
convergence, without any pointwise second-jet convergence. -/
private theorem weak_selectedSecond_of_compact_L1_limit (mixed:Bool) {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v f:Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K → K⊆U → ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z)
    (hv:∀K:Set Plane,IsCompact K → K⊆U → IntegrableOn v K volume)
    (hf:∀K:Set Plane,IsCompact K → K⊆U → IntegrableOn f K volume)
    (hval:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0))
    (hsrc:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|selectedSecond mixed (q n) z-f z|) atTop (𝓝 0)):
    ∀φ:Plane→ℝ,IsSmoothTestOn U φ →
      (∫z,v z*selectedSecond mixed φ z)=∫z,f z*φ z:=by
  intro φ hφ
  let K:=tsupport φ
  have hK:IsCompact K:=hφ.2.1
  have hKU:K⊆U:=hφ.2.2
  obtain ⟨O,hO,hKO,hOU,hOc⟩:=exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨k,hk⟩:=eventually_atTop.1 (hq (closure O) hOc hOU)
  let shift:ℕ→ℕ:=fun n=>k+n
  have hshift:StrictMono shift:=fun a b hab=>Nat.add_lt_add_left hab k
  let Q (n:ℕ):=q (shift n)
  let F (n:ℕ):=selectedSecond mixed (Q n)
  have hQ(n:ℕ)(z:Plane)(hz:z∈O):ContDiffAt ℝ ∞ (Q n) z:=
    hk (shift n) (Nat.le_add_right k n) z (subset_closure hz)
  have hI(n:ℕ):IntegrableOn (Q n) K volume∧IntegrableOn (F n) K volume:=by
    have hqC:ContinuousOn (Q n) K:=fun z hz=>(hQ n z (hKO hz)).continuousAt.continuousWithinAt
    have hfC:ContinuousOn (F n) K:=fun z hz=>(selectedSecond_contDiffAt mixed (hQ n z (hKO hz))).continuousAt.continuousWithinAt
    exact ⟨hqC.integrableOn_compact hK,hfC.integrableOn_compact hK⟩
  have hvlim:Tendsto (fun n=>∫z in K,|Q n z-v z|) atTop (𝓝 0):=
    (hval K hK hKU).comp hshift.tendsto_atTop
  have hflim:Tendsto (fun n=>∫z in K,|F n z-f z|) atTop (𝓝 0):=
    (hsrc K hK hKU).comp hshift.tendsto_atTop
  have hφD:=selectedSecond_test mixed hφ
  have L:=integral_weighted_L1_limit hK.measurableSet Q v (selectedSecond mixed φ)
    hφD.continuous hφD.2.1 (selectedSecond_support mixed hφ.1 hφ.2.1)
    (fun n=>(hI n).1) (hv K hK hKU) hvlim
  have H:=integral_weighted_L1_limit hK.measurableSet F f φ
    hφ.continuous hφ.2.1 (Subset.rfl) (fun n=>(hI n).2) (hf K hK hKU) hflim
  have hφO:IsSmoothTestOn O φ:=⟨hφ.1,hφ.2.1,hKO⟩
  have E:(fun n=>∫z,Q n z*selectedSecond mixed φ z)=(fun n=>∫z,F n z*φ z):=
    funext fun n=>selectedSecond_green_open mixed hO (hQ n) hφO
  rw [E] at L
  exact tendsto_nhds_unique L H

theorem weak_tracelessSecond_of_compact_L1_limit {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v f:Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K → K⊆U → ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z)
    (hv:∀K:Set Plane,IsCompact K → K⊆U → IntegrableOn v K volume)
    (hf:∀K:Set Plane,IsCompact K → K⊆U → IntegrableOn f K volume)
    (hval:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0))
    (hsrc:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|tracelessSecond (q n) z-f z|) atTop (𝓝 0)):
    ∀φ:Plane→ℝ,IsSmoothTestOn U φ →
      (∫z,v z*tracelessSecond φ z)=∫z,f z*φ z:=
  weak_selectedSecond_of_compact_L1_limit false hU q v f hq hv hf hval hsrc

theorem weak_mixedSecond_of_compact_L1_limit {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v f:Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K → K⊆U → ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z)
    (hv:∀K:Set Plane,IsCompact K → K⊆U → IntegrableOn v K volume)
    (hf:∀K:Set Plane,IsCompact K → K⊆U → IntegrableOn f K volume)
    (hval:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0))
    (hsrc:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|mixedSecond (q n) z-f z|) atTop (𝓝 0)):
    ∀φ:Plane→ℝ,IsSmoothTestOn U φ →
      (∫z,v z*mixedSecond φ z)=∫z,f z*φ z:=
  weak_selectedSecond_of_compact_L1_limit true hU q v f hq hv hf hval hsrc

private theorem compactTest_integrable_global {U:Set Plane}(hU:IsOpen U){u φ:Plane→ℝ}
    (hu:ContinuousOn u U)(hφ:IsSmoothTestOn U φ):Integrable (fun z=>u z*φ z) volume:=by
  have hi:=integrableOn_mul_test (hu.locallyIntegrableOn hU.measurableSet) hφ
  have E:U.indicator (fun z=>u z*φ z)=(fun z=>u z*φ z):=by
    funext z
    by_cases hz:z∈U
    · simp [hz]
    · simp [hz,image_eq_zero_of_notMem_tsupport (fun h=>hz (hφ.2.2 h))]
  rw [←E]
  exact (integrable_indicator_iff hU.measurableSet).mpr hi

/-- If the actual limiting function is smooth and the source continuous,
the weak identity determines its classical traceless second derivative. -/
private theorem selectedSecond_eq_of_weak (mixed:Bool) {U:Set Plane}(hU:IsOpen U){v f:Plane→ℝ}
    (hv:ContDiffOn ℝ ∞ v U)(hf:ContinuousOn f U)
    (hw:∀φ:Plane→ℝ,IsSmoothTestOn U φ → (∫z,v z*selectedSecond mixed φ z)=∫z,f z*φ z):
    EqOn (selectedSecond mixed v) f U:=by
  have hd:ContinuousOn (selectedSecond mixed v) U:=fun z hz=>
    (selectedSecond_contDiffAt mixed (hv.contDiffAt (hU.mem_nhds hz))).continuousAt.continuousWithinAt
  have hdiff:ContinuousOn (fun z=>selectedSecond mixed v z-f z) U:=hd.sub hf
  have hz:∀ᵐ z ∂(volume:Measure Plane),z∈U → selectedSecond mixed v z-f z=0:=by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hdiff.locallyIntegrableOn hU.measurableSet)
    intro φ hφ hc hs
    have ht:IsSmoothTestOn U φ:=⟨hφ,hc,hs⟩
    have H:=hw φ ht
    rw [selectedSecond_green_open mixed hU (fun z hz=>hv.contDiffAt (hU.mem_nhds hz)) ht] at H
    have I1:=compactTest_integrable_global hU hd ht
    have I2:=compactTest_integrable_global hU hf ht
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub (by simpa only [mul_comm] using I1) (by simpa only [mul_comm] using I2)]
    simpa only [mul_comm] using sub_eq_zero.mpr H
  have he:(fun z=>selectedSecond mixed v z-f z)=ᵐ[volume.restrict U] fun _=>0:=
    (ae_restrict_iff' hU.measurableSet).2 hz
  have E:=Measure.eqOn_open_of_ae_eq he hU hdiff continuousOn_const
  exact fun z hz=>sub_eq_zero.mp (E hz)

theorem tracelessSecond_eq_of_weak {U:Set Plane}(hU:IsOpen U){v f:Plane→ℝ}
    (hv:ContDiffOn ℝ ∞ v U)(hf:ContinuousOn f U)
    (hw:∀φ:Plane→ℝ,IsSmoothTestOn U φ → (∫z,v z*tracelessSecond φ z)=∫z,f z*φ z):
    EqOn (tracelessSecond v) f U:=
  selectedSecond_eq_of_weak false hU hv hf hw

theorem mixedSecond_eq_of_weak {U:Set Plane}(hU:IsOpen U){v f:Plane→ℝ}
    (hv:ContDiffOn ℝ ∞ v U)(hf:ContinuousOn f U)
    (hw:∀φ:Plane→ℝ,IsSmoothTestOn U φ → (∫z,v z*mixedSecond φ z)=∫z,f z*φ z):
    EqOn (mixedSecond v) f U:=
  selectedSecond_eq_of_weak true hU hv hf hw

/-- The usual compact-uniform value convergence supplies the actual
compact L¹ value limit; the traceless sources converge in local L¹.
No derivative convergence beyond the explicit smoothness assumptions
is needed for this distributional passage. -/
private theorem selectedSecond_eq_of_compact_uniform_L1_source (mixed:Bool) {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v f:Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K → K⊆U → ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z)
    (hv:ContDiffOn ℝ ∞ v U)(hf:ContinuousOn f U)
    (hval:∀K:Set Plane,IsCompact K → K⊆U → TendstoUniformlyOn q v atTop K)
    (hsrc:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|selectedSecond mixed (q n) z-f z|) atTop (𝓝 0)):
    EqOn (selectedSecond mixed v) f U:=by
  have hL:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0):=by
    intro K hK hKU
    apply Metric.tendsto_nhds.2
    intro ε hε
    let V:=volume.real K
    have hV:0≤V:=measureReal_nonneg
    let η:=ε/(V+1)
    have hη:0<η:=div_pos hε (by positivity)
    have hηV:η*V<ε:=by
      have E:η*(V+1)=ε:=by dsimp [η];field_simp
      linarith
    filter_upwards [hq K hK hKU,(Metric.tendstoUniformlyOn_iff.mp (hval K hK hKU)) η hη] with n hn hnear
    have hc:ContinuousOn (q n) K:=fun z hz=>(hn z hz).continuousAt.continuousWithinAt
    have hI:IntegrableOn (fun z=>|q n z-v z|) K volume:=
      ((hc.sub (hv.continuousOn.mono hKU)).abs).integrableOn_compact hK
    have hconst:IntegrableOn (fun _:Plane=>η) K volume:=
      continuous_const.continuousOn.integrableOn_compact hK
    have H:=setIntegral_mono_on hI hconst hK.measurableSet (fun z hz=>by
      have HH:=hnear z hz
      rw [Real.dist_eq,abs_sub_comm] at HH
      exact HH.le)
    rw [integral_const,smul_eq_mul,show (volume.restrict K).real univ=V by simp [V,measureReal_def]] at H
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
    exact H.trans_lt (by simpa only [mul_comm] using hηV)
  apply selectedSecond_eq_of_weak mixed hU hv hf
  exact weak_selectedSecond_of_compact_L1_limit mixed hU q v f hq
    (fun K hK hKU=>(hv.continuousOn.mono hKU).integrableOn_compact hK)
    (fun K hK hKU=>(hf.mono hKU).integrableOn_compact hK) hL hsrc

theorem tracelessSecond_eq_of_compact_uniform_L1_source {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v f:Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K → K⊆U → ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z)
    (hv:ContDiffOn ℝ ∞ v U)(hf:ContinuousOn f U)
    (hval:∀K:Set Plane,IsCompact K → K⊆U → TendstoUniformlyOn q v atTop K)
    (hsrc:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|tracelessSecond (q n) z-f z|) atTop (𝓝 0)):
    EqOn (tracelessSecond v) f U:=
  selectedSecond_eq_of_compact_uniform_L1_source false hU q v f hq hv hf hval hsrc

theorem mixedSecond_eq_of_compact_uniform_L1_source {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v f:Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K → K⊆U → ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z)
    (hv:ContDiffOn ℝ ∞ v U)(hf:ContinuousOn f U)
    (hval:∀K:Set Plane,IsCompact K → K⊆U → TendstoUniformlyOn q v atTop K)
    (hsrc:∀K:Set Plane,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|mixedSecond (q n) z-f z|) atTop (𝓝 0)):
    EqOn (mixedSecond v) f U:=
  selectedSecond_eq_of_compact_uniform_L1_source true hU q v f hq hv hf hval hsrc

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
