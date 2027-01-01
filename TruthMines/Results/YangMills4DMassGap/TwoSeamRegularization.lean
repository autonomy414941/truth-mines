/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoSeamReplica
import Mathlib.Tactic

/-! # Endpoint densities with zeros

For a bounded nonnegative representative of each terminal density,
add epsilon to the four replica-space endpoint densities themselves.
This is not an assertion of a uniform derivative bound as epsilon
goes to zero. The actual double integral has the asserted limit by
the exact four finite endpoint integrals and their positivity. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable {Ω:Type*}[MeasurableSpace Ω]

def endpointCoefficients (H00 H10 H01 H11:Ω→ℝ)(x:Ω):Coeff :=
  (H00 x,H10 x-H00 x,H01 x-H00 x,H11 x-H10 x-H01 x+H00 x)

theorem endpointCoefficients_measurable (H00 H10 H01 H11:Ω→ℝ)
    (h00:Measurable H00)(h10:Measurable H10)(h01:Measurable H01)(h11:Measurable H11):
    Measurable (endpointCoefficients H00 H10 H01 H11) :=
  h00.prodMk ((h10.sub h00).prodMk ((h01.sub h00).prodMk (((h11.sub h10).sub h01).add h00)))

omit [MeasurableSpace Ω] in
theorem endpointCoefficients_bound (H00 H10 H01 H11:Ω→ℝ)
    {B:ℝ}(hB:0≤B)
    (h00:∀ x,‖H00 x‖≤B)(h10:∀ x,‖H10 x‖≤B)(h01:∀ x,‖H01 x‖≤B)(h11:∀ x,‖H11 x‖≤B)(x:Ω):
    ‖endpointCoefficients H00 H10 H01 H11 x‖≤4*B:=by
  unfold endpointCoefficients
  simp only [Prod.norm_def,max_le_iff]
  refine ⟨by linarith [h00 x],by linarith [norm_sub_le (H10 x) (H00 x),h10 x,h00 x],
    by linarith [norm_sub_le (H01 x) (H00 x),h01 x,h00 x],?_⟩
  linarith [norm_add_le (H11 x-H10 x-H01 x) (H00 x),norm_sub_le (H11 x-H10 x) (H01 x),
    norm_sub_le (H11 x) (H10 x),h11 x,h10 x,h01 x,h00 x]

def regularizedAction (q:Ω→ℝ)(eps:ℝ)(x:Ω):ℝ := -Real.log (q x+eps)

omit [MeasurableSpace Ω] in
theorem regularizedAction_bound (q:Ω→ℝ){B eps:ℝ}(heps:0<eps)
    (hq:∀ x,0≤q x)(hqB:∀ x,q x≤B)(x:Ω):
    ‖regularizedAction q eps x‖≤|Real.log eps|+|Real.log (B+eps)|:=by
  have h0:0<q x+eps:=by linarith [hq x]
  have h1:=Real.log_le_log heps (show eps≤q x+eps by linarith [hq x])
  have h2:=Real.log_le_log h0 (show q x+eps≤B+eps by linarith [hqB x])
  unfold regularizedAction
  rw [Real.norm_eq_abs,abs_neg,abs_le]
  constructor <;> linarith [le_abs_self (Real.log (B+eps)),neg_le_abs (Real.log eps),
    abs_nonneg (Real.log (B+eps)),abs_nonneg (Real.log eps)]

variable (L:ℕ)(K:Fin 3→ℕ)[NeZero L][NeZero (2*L)]
  [∀ i,NeZero (shortLengths L K i)][∀ i,NeZero (shortLengths (2*L) K i)]

def density00 (Qs:GaugeConfig 2 (shortLengths L K)→ℝ)(q:Replicas L K):ℝ :=
  Qs q.1*Qs q.2

def density10 (Qd:GaugeConfig 2 (shortLengths (2*L) K)→ℝ)(q:Replicas L K):ℝ :=
  Qd (doubledConfig L K q)

def densityRegularization
    (Qs:GaugeConfig 2 (shortLengths L K)→ℝ)(Qd:GaugeConfig 2 (shortLengths (2*L) K)→ℝ)
    (eps:ℝ):Replicas L K→Coeff :=
  endpointCoefficients
    (regularizedAction (density00 L K Qs) eps)
    (regularizedAction (density10 L K Qd) eps)
    (regularizedAction (density10 L K Qd∘seamExchange L K) eps)
    (regularizedAction (density00 L K Qs∘seamExchange L K) eps)

def regularizedResponseIntegral
    (Qs:GaugeConfig 2 (shortLengths L K)→ℝ)(Qd:GaugeConfig 2 (shortLengths (2*L) K)→ℝ)
    (eps:ℝ):ℝ :=
  ∫ u in (0:ℝ)..1,∫ v in (0:ℝ)..1,
    response (replicaMeasure L K) (densityRegularization L K Qs Qd eps) u v

theorem regularizedResponseIntegral_eq
    (Qs:GaugeConfig 2 (shortLengths L K)→ℝ)(Qd:GaugeConfig 2 (shortLengths (2*L) K)→ℝ)
    (hs:Measurable Qs)(hd:Measurable Qd)
    {B eps:ℝ}(hB:0≤B)(heps:0<eps)
    (hss:∀ q,0≤Qs q)(hdd:∀ q,0≤Qd q)
    (hsB:∀ q,Qs q≤B)(hdB:∀ q,Qd q≤B)
    (hZs:0<∫ q,Qs q ∂configHaar 2 (shortLengths L K))
    (hZd:0<∫ q,Qd q ∂configHaar 2 (shortLengths (2*L) K)):
    regularizedResponseIntegral L K Qs Qd eps =
      2*(Real.log ((∫ q,Qs q ∂configHaar 2 (shortLengths L K))^2+eps)-
        Real.log ((∫ q,Qd q ∂configHaar 2 (shortLengths (2*L) K))+eps)):=by
  let μ:=replicaMeasure L K
  let p:=densityRegularization L K Qs Qd eps
  let f:=density00 L K Qs
  let g:=density10 L K Qd
  let e:=seamExchange L K
  let B':=max (B^2) B
  have hf:Measurable f:=(hs.comp measurable_fst).mul (hs.comp measurable_snd)
  have hg:Measurable g:=hd.comp (doubledConfig L K).measurable
  have hf0(x:Replicas L K):0≤f x:=mul_nonneg (hss x.1) (hss x.2)
  have hg0(x:Replicas L K):0≤g x:=hdd _
  have hfB(x:Replicas L K):f x≤B':=by
    change Qs x.1*Qs x.2≤_
    exact (mul_le_mul (hsB x.1) (hsB x.2) (hss x.2) hB).trans (by rw [←pow_two];exact le_max_left _ _)
  have hgB(x:Replicas L K):g x≤B':=(hdB _).trans (le_max_right _ _)
  have hM:Measurable p:=endpointCoefficients_measurable _ _ _ _
    ((Real.measurable_log.comp (hf.add_const eps)).neg)
    ((Real.measurable_log.comp (hg.add_const eps)).neg)
    ((Real.measurable_log.comp ((hg.comp e.measurable).add_const eps)).neg)
    ((Real.measurable_log.comp ((hf.comp e.measurable).add_const eps)).neg)
  let C:=|Real.log eps|+|Real.log (B'+eps)|
  have hC:0≤C:=by dsimp [C];positivity
  have hP:∀ᵐ q ∂μ,‖p q‖≤4*C:=Eventually.of_forall fun q=>
    endpointCoefficients_bound _ _ _ _ hC
      (regularizedAction_bound f heps hf0 hfB) (regularizedAction_bound g heps hg0 hgB)
      (regularizedAction_bound (g∘e) heps (fun q=>hg0 (e q)) (fun q=>hgB (e q)))
      (regularizedAction_bound (f∘e) heps (fun q=>hf0 (e q)) (fun q=>hfB (e q))) q
  have hfi:Integrable f μ:= (integrable_const B').mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun q=>by simpa only [Real.norm_of_nonneg (hf0 q)] using hfB q)
  have hgi:Integrable g μ:= (integrable_const B').mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun q=>by simpa only [Real.norm_of_nonneg (hg0 q)] using hgB q)
  let Zs:=∫ q,Qs q ∂configHaar 2 (shortLengths L K)
  let Zd:=∫ q,Qd q ∂configHaar 2 (shortLengths (2*L) K)
  have hfI:(∫ q,f q ∂μ)=Zs^2:=by
    unfold f density00 μ replicaMeasure Zs
    rw [pow_two];exact integral_prod_mul Qs Qs
  have hgI:(∫ q,g q ∂μ)=Zd:=(doubledConfig_preserving L K).integral_comp' Qd
  have hfs:(∫ q,f q+eps ∂μ)=Zs^2+eps:=by
    rw [integral_add hfi (integrable_const eps),hfI];simp
  have hgs:(∫ q,g q+eps ∂μ)=Zd+eps:=by
    rw [integral_add hgi (integrable_const eps),hgI];simp
  have h00 (q:Replicas L K):weight (0,0) (p q)=f q+eps:=by
    have h:-(action 0 0 (p q))=Real.log (f q+eps):=by
      unfold p densityRegularization action endpointCoefficients regularizedAction f;ring
    unfold weight;rw [h,Real.exp_log (by linarith [hf0 q])]
  have h10 (q:Replicas L K):weight (1,0) (p q)=g q+eps:=by
    have h:-(action 1 0 (p q))=Real.log (g q+eps):=by
      unfold p densityRegularization action endpointCoefficients regularizedAction g;ring
    unfold weight;rw [h,Real.exp_log (by linarith [hg0 q])]
  have h01 (q:Replicas L K):weight (0,1) (p q)=g (e q)+eps:=by
    have h:-(action 0 1 (p q))=Real.log (g (e q)+eps):=by
      unfold p densityRegularization action endpointCoefficients regularizedAction g e
      simp only [Function.comp_apply];ring
    unfold weight;rw [h,Real.exp_log (by linarith [hg0 (e q)])]
  have h11 (q:Replicas L K):weight (1,1) (p q)=f (e q)+eps:=by
    have h:-(action 1 1 (p q))=Real.log (f (e q)+eps):=by
      unfold p densityRegularization action endpointCoefficients regularizedAction f e
      simp only [Function.comp_apply];ring
    unfold weight;rw [h,Real.exp_log (by linarith [hf0 (e q)])]
  have h00I:partition μ p 0 0=Zs^2+eps:=by simp only [partition,paramIntegral,h00];exact hfs
  have h10I:partition μ p 1 0=Zd+eps:=by simp only [partition,paramIntegral,h10];exact hgs
  have h01I:partition μ p 0 1=Zd+eps:=by
    simp only [partition,paramIntegral,h01]
    exact ((seamExchange_preserving L K).integral_comp' (fun q=>g q+eps)).trans hgs
  have h11I:partition μ p 1 1=Zs^2+eps:=by
    simp only [partition,paramIntegral,h11]
    exact ((seamExchange_preserving L K).integral_comp' (fun q=>f q+eps)).trans hfs
  have hZs':0<Zs^2+eps:=by positivity
  have hZd':0<Zd+eps:=by dsimp [Zd];linarith
  let S:=Real.sqrt (Zs^2+eps)
  have hS:0<S:=Real.sqrt_pos.2 hZs'
  have hSsq:S^2=Zs^2+eps:=Real.sq_sqrt hZs'.le
  change (∫ u in (0:ℝ)..1,∫ v in (0:ℝ)..1,response μ p u v)=_
  rw [integrated_response μ p hM hP S (Zd+eps) hS hZd'
      (h00I.trans hSsq.symm) (h11I.trans hSsq.symm) h10I h01I]
  change 2*(2*Real.log S-Real.log (Zd+eps))=
    2*(Real.log (Zs^2+eps)-Real.log (Zd+eps))
  rw [←hSsq,Real.log_pow]
  ring

/-- The integrated mixed response of the regularized actual endpoints
converges to twice the true signed log defect. No termwise derivative
bound uniform in epsilon is inferred. -/
theorem regularizedResponseIntegral_tendsto
    (Qs:GaugeConfig 2 (shortLengths L K)→ℝ)(Qd:GaugeConfig 2 (shortLengths (2*L) K)→ℝ)
    (hs:Measurable Qs)(hd:Measurable Qd)
    {B:ℝ}(hB:0≤B)(hss:∀ q,0≤Qs q)(hdd:∀ q,0≤Qd q)
    (hsB:∀ q,Qs q≤B)(hdB:∀ q,Qd q≤B)
    (hZs:0<∫ q,Qs q ∂configHaar 2 (shortLengths L K))
    (hZd:0<∫ q,Qd q ∂configHaar 2 (shortLengths (2*L) K)):
    Tendsto (regularizedResponseIntegral L K Qs Qd) (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (2*(2*Real.log (∫ q,Qs q ∂configHaar 2 (shortLengths L K))-
        Real.log (∫ q,Qd q ∂configHaar 2 (shortLengths (2*L) K))))) := by
  let Zs:=∫ q,Qs q ∂configHaar 2 (shortLengths L K)
  let Zd:=∫ q,Qd q ∂configHaar 2 (shortLengths (2*L) K)
  have hS:0<Zs^2:=by exact pow_pos hZs 2
  have h0:Tendsto (fun eps:ℝ=>2*(Real.log (Zs^2+eps)-Real.log (Zd+eps))) (𝓝 0)
    (𝓝 (2*(Real.log (Zs^2)-Real.log Zd))) := by
    have hs':ContinuousAt (fun eps:ℝ=>Real.log (Zs^2+eps)) 0:=
      (Real.continuousAt_log (by simpa using hS.ne')).comp (continuous_const.add continuous_id).continuousAt
    have hd':ContinuousAt (fun eps:ℝ=>Real.log (Zd+eps)) 0:=
      (Real.continuousAt_log (by simpa using hZd.ne')).comp (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using (hs'.tendsto.sub hd'.tendsto).const_mul 2
  rw [Real.log_pow] at h0
  have h1:=h0.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (regularizedResponseIntegral_eq L K Qs Qd hs hd hB heps hss hdd hsB hdB hZs hZd).symm

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
