/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskVanishingGradient
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # The constant local limit of the vanishing-gradient sequence

A single scalar subsequence of the unit-disk averages suffices.
The actual local means on any larger disk differ by an integral of
the two centered fluctuations over the unit disk. The centered
moment estimates therefore identify one constant on the whole plane.
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem disk_mean_compare (u:Plane→ℝ){R S:ℝ}(hR:1≤R)(hRS:R<S)
    (hu:ContDiffOn ℝ ∞ u (ball 0 S)):
    |diskMean u 0 R-diskMean u 0 1|≤
      ((∫x in ball (0:Plane) R,|u x-diskMean u 0 R|)+
        (∫x in ball (0:Plane) 1,|u x-diskMean u 0 1|))/
          volume.real (ball (0:Plane) 1):=by
  let a:=diskMean u 0 R
  let b:=diskMean u 0 1
  have hCR:ContinuousOn u (closedBall (0:Plane) R):=
    hu.continuousOn.mono (closedBall_subset_ball hRS)
  have hC1:ContinuousOn u (closedBall (0:Plane) 1):=
    hCR.mono (closedBall_subset_closedBall hR)
  have hA:IntegrableOn (fun x=>|u x-a|) (ball 0 R):=
    ((hCR.sub continuousOn_const).abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hA1:=hA.mono_set (ball_subset_ball hR)
  have hB:IntegrableOn (fun x=>|u x-b|) (ball 0 1):=
    ((hC1.sub continuousOn_const).abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hc:IntegrableOn (fun _:Plane=>|a-b|) (ball 0 1):=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall (0:Plane) 1)).mono_set ball_subset_closedBall
  have hpt(x:Plane):|a-b|≤|u x-a|+|u x-b|:=by
    simpa only [abs_sub_comm a (u x)] using abs_sub_le a (u x) b
  have H:=setIntegral_mono_on hc (hA1.add hB) measurableSet_ball (fun x _=>hpt x)
  simp only [Pi.add_apply] at H
  rw [integral_add hA1 hB] at H
  have ec:(∫_:Plane in ball (0:Plane) 1,|a-b|)=volume.real (ball (0:Plane) 1)*|a-b|:=by
    simp [integral_const,measureReal_def,smul_eq_mul]
  rw [ec] at H
  have hA' := setIntegral_mono_set hA (Eventually.of_forall fun _=>abs_nonneg _)
    (Eventually.of_forall (ball_subset_ball hR))
  have hV:=diskVolumeReal_pos (0:Plane) zero_lt_one
  apply (le_div_iff₀ hV).2
  rw [mul_comm]
  exact H.trans (add_le_add hA' le_rfl)

private theorem abs_sub_pow_bound (x y z:ℝ)(k:ℕ):
    |x-z|^k≤(2:ℝ)^k*(|x-y|^k+|y-z|^k):=by
  let a:=|x-y|
  let b:=|y-z|
  have a0:0≤a:=abs_nonneg _
  have b0:0≤b:=abs_nonneg _
  have hab:a+b≤2*max a b:=by linarith [le_max_left a b,le_max_right a b]
  calc
    _≤(a+b)^k:=pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le x y z) _
    _≤(2*max a b)^k:=pow_le_pow_left₀ (add_nonneg a0 b0) hab _
    _=(2:ℝ)^k*(max a b)^k:=mul_pow _ _ _
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total a b with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg a0 _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg b0 _)

/-- The same actual subsequence converges to a constant in each
integer local moment, and has every fixed exponential moment.
All finite-order statements are made on genuine Euclidean disks. -/
theorem exists_vanishing_gradient_constant_limit
    (u:ℕ→Plane→ℝ)
    (hlocal:∀ R:ℝ,0<R→∃ M:ℝ,0≤M∧∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (u n) (ball 0 (4*R))∧
        (∫x in ball (0:Plane) R,|u n x|)≤M)
    (hE:∀R:ℝ,0<R→Tendsto (fun n=>diskDirichletEnergy (u n) 0 R) atTop (𝓝 0)):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃ pInf:ℝ,∀ R:ℝ,0<R→
      (∀ k:ℕ,1≤k→
        (∀ᶠ n in atTop,IntegrableOn (fun x=>|u (ψ n) x-pInf|^k) (ball 0 R))∧
        Tendsto (fun n=>∫x in ball (0:Plane) R,|u (ψ n) x-pInf|^k) atTop (𝓝 0))∧
      (∀ s:ℝ,0≤s→∃C:ℝ,∀ᶠ n in atTop,
        IntegrableOn (fun x=>Real.exp (s*|u (ψ n) x|)) (ball 0 R)∧
          (∫x in ball (0:Plane) R,Real.exp (s*|u (ψ n) x|))≤C):=by
  let mean (R:ℝ)(n:ℕ):ℝ:=diskMean (u n) 0 R
  obtain ⟨M₁,hM₁,h₁⟩:=hlocal 1 zero_lt_one
  let K:=M₁/volume.real (ball (0:Plane) 1)
  have hbox:∀ᶠ n in atTop,mean 1 n∈Icc (-K) K:=by
    filter_upwards [h₁] with n hn
    exact abs_le.mp (diskMean_abs_le_mass (0:Plane) zero_lt_one hn.2)
  obtain ⟨pInf,_,ψ,hψ,hψlim⟩:=isCompact_Icc.tendsto_subseq' hbox.frequently
  have hm₁:Tendsto (fun n=>mean 1 (ψ n)) atTop (𝓝 pInf):=hψlim
  have hd1:∀ r:ℝ,0<r→Tendsto (fun n=>
      ∫x in ball (0:Plane) r,|u n x-mean r n|) atTop (𝓝 0):=by
    intro r hr
    obtain ⟨M,hM,h⟩:=hlocal r hr
    exact diskMean_vanishing_L1 u 0 hr (by linarith) (h.mono fun _ hn=>hn.1) (hE r hr)
  have compare:∀r:ℝ,1≤r→Tendsto (fun n=>|mean r n-mean 1 n|) atTop (𝓝 0):=by
    intro r hr
    have r0:0<r:=by linarith
    obtain ⟨M,hM,hev⟩:=hlocal r r0
    have hlim:Tendsto (fun n=>((∫x in ball (0:Plane) r,|u n x-mean r n|)+
        (∫x in ball (0:Plane) 1,|u n x-mean 1 n|))/
          volume.real (ball (0:Plane) 1)) atTop (𝓝 0):=by
      simpa using ((hd1 r r0).add (hd1 1 zero_lt_one)).div_const (volume.real (ball (0:Plane) 1))
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ hlim
    filter_upwards [hev] with n hn
    exact disk_mean_compare (u n) hr (by linarith) hn.1
  refine ⟨ψ,hψ,pInf,?_⟩
  intro R hR
  obtain ⟨M,hM,h⟩:=hlocal R hR
  constructor
  · intro k hk
    let r:=max R 1
    have hr:1≤r:=le_max_right _ _
    have Rr:R≤r:=le_max_left _ _
    have r0:0<r:=by linarith
    obtain ⟨M',hM',hev⟩:=hlocal r r0
    have hmean:Tendsto (fun n=>|mean r (ψ n)-pInf|) atTop (𝓝 0):=by
      have h₁:Tendsto (fun n=>|mean 1 (ψ n)-pInf|) atTop (𝓝 0):=by
        simpa using (hm₁.sub_const pInf).abs
      have ht:=((compare r hr).comp hψ.tendsto_atTop).add h₁
      apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ (by simpa [Function.comp_def] using ht)
      exact Eventually.of_forall fun n=>abs_sub_le _ _ _
    have hmoment:Tendsto (fun n=>∫x in ball (0:Plane) r,|u (ψ n) x-mean r (ψ n)|^k) atTop (𝓝 0):=by
      by_cases h:k=1
      · subst k
        simpa [Function.comp_def] using (hd1 r r0).comp hψ.tendsto_atTop
      · exact (diskMean_vanishing_moment u 0 r0 (by linarith)
          (hev.mono fun _ hn=>hn.1) (hE r r0) (by omega : 2≤k)).comp hψ.tendsto_atTop
    have hcont:∀ᶠ n in atTop,ContinuousOn (u (ψ n)) (closedBall 0 r):=by
      filter_upwards [hψ.tendsto_atTop.eventually hev] with n hn
      exact hn.1.continuousOn.mono (closedBall_subset_ball (by linarith))
    have hInt:∀ᶠ n in atTop,IntegrableOn (fun x=>|u (ψ n) x-pInf|^k) (ball 0 r):=by
      filter_upwards [hcont] with n hn
      exact (((hn.sub continuousOn_const).abs.pow k).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    refine ⟨hInt.mono (fun _ hn=>hn.mono_set (ball_subset_ball Rr)),?_⟩
    have ht:Tendsto (fun n=>(2:ℝ)^k*((∫x in ball (0:Plane) r,|u (ψ n) x-mean r (ψ n)|^k)+
        volume.real (ball (0:Plane) r)*|mean r (ψ n)-pInf|^k)) atTop (𝓝 0):=by
      simpa [zero_pow (by omega : k≠0)] using
        (hmoment.add ((hmean.pow k).const_mul (volume.real (ball (0:Plane) r)))).const_mul ((2:ℝ)^k)
    apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _) _ ht
    filter_upwards [hcont,hInt] with n hn hIn
    have hsmall:=setIntegral_mono_set hIn (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball Rr))
    refine hsmall.trans ?_
    have hi:IntegrableOn (fun x=>|u (ψ n) x-mean r (ψ n)|^k) (ball 0 r):=
      ((hn.sub continuousOn_const).abs.pow k).integrableOn_compact
        (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
    have hc:IntegrableOn (fun _:Plane=>|mean r (ψ n)-pInf|^k) (ball 0 r):=
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0:Plane) r)).mono_set ball_subset_closedBall
    have H:=setIntegral_mono_on hIn ((hi.add hc).const_mul ((2:ℝ)^k)) measurableSet_ball
      (fun x _=>abs_sub_pow_bound (u (ψ n) x) (mean r (ψ n)) pInf k)
    rw [integral_const_mul] at H
    simp only [Pi.add_apply] at H
    rw [integral_add hi hc] at H
    simpa [integral_const,measureReal_def,smul_eq_mul] using H
  · intro s hs
    obtain ⟨C,hC⟩:=disk_local_exponential_uniform u 0 hR (by linarith) hs
      (h.mono fun _ hn=>hn.1) (hE R hR) (h.mono fun _ hn=>hn.2)
    exact ⟨C,hψ.tendsto_atTop.eventually hC⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
