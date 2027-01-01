/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAngularCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAngularCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit
import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Static regular fields and the actual weak edge equation

The logarithm of the positive density yields the other regular
field equation. For a test which may touch the collapsed edge, a
one-sided smooth cutoff has uniformly bounded normal-coordinate
times derivative. Ordinary local integrability then makes the
cutoff error disappear. No boundary regularity or trace is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem static_partial_smoothAt {f:E₂→ℝ}{z:E₂}
    (h:ContDiffAt ℝ ∞ f z)(i:Fin 2):ContDiffAt ℝ ∞ (partialDeriv i f) z:=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem static_conductivity_eq {q h:E₂→ℝ}{z:E₂}
    (hq:ContDiffAt ℝ ∞ q z)(hh:ContDiffAt ℝ ∞ h z)(hpos:0<q z):
    conductivityDiv q h z=q z*(Δ h z-cornerStaticDrift q h z):=by
  unfold conductivityDiv cornerStaticDrift
  rw [euclidean_laplacian_eq_partial_sum hh]
  simp only [Fin.sum_univ_two]
  rw [
    partialDeriv_mul (hq.differentiableAt (by simp)) ((static_partial_smoothAt hh 0).differentiableAt (by simp)),
    partialDeriv_mul (hq.differentiableAt (by simp)) ((static_partial_smoothAt hh 1).differentiableAt (by simp))]
  field_simp [hpos.ne']
  ring

/-- Both regular fields satisfy the same inhomogeneous weighted
divergence equation, with the literal negative half source. -/
theorem cornerStatic_regularFields_divergence {U:Set E₂}(hU:IsOpen U)
    {q p Q:E₂→ℝ}(hq:ContDiffOn ℝ ∞ q U)(hp:ContDiffOn ℝ ∞ p U)
    (hpos:∀z∈U,0<q z)
    (hQ:∀z∈U,Δ q z= -Q z*q z)
    (hP:∀z∈U,Δ p z=cornerStaticDrift q p z-Q z/2):
    let a:=fun z=>Real.log (q z)-p z
    ContDiffOn ℝ ∞ a U∧∀z∈U,
      Δ a z=cornerStaticDrift q a z-Q z/2∧
      conductivityDiv q p z= -Q z*q z/2∧
      conductivityDiv q a z= -Q z*q z/2:=by
  let f:=fun z=>Real.log (q z)
  let a:=fun z=>f z-p z
  have hf:ContDiffOn ℝ ∞ f U:=hq.log (fun z hz=>(hpos z hz).ne')
  have ha:ContDiffOn ℝ ∞ a U:=hf.sub hp
  refine ⟨ha,?_⟩
  intro z hz
  have hqs:=hq.contDiffAt (hU.mem_nhds hz)
  have hps:=hp.contDiffAt (hU.mem_nhds hz)
  have hfs:=hf.contDiffAt (hU.mem_nhds hz)
  have has:=ha.contDiffAt (hU.mem_nhds hz)
  have hg(i:Fin 2):(fun w=>q w*partialDeriv i f w)=ᶠ[𝓝 z] partialDeriv i q:=by
    filter_upwards [hU.mem_nhds hz] with w hw
    change q w*partialDeriv i (fun z=>Real.log (q z)) w=_
    rw [partial_log_at ((hq.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
      (hpos w hw).ne']
    field_simp [(hpos w hw).ne']
  have hdivlog:conductivityDiv q f z=Δ q z:=by
    unfold conductivityDiv
    rw [euclidean_laplacian_eq_partial_sum hqs]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun L:E₂→L[ℝ]ℝ=>L (stdBasis i)) (hg i).fderiv_eq
  have hdivp:conductivityDiv q p z= -Q z*q z/2:=by
    rw [static_conductivity_eq hqs hps (hpos z hz),hP z hz]
    ring
  have hdivsub:conductivityDiv q a z=conductivityDiv q f z-conductivityDiv q p z:=by
    unfold conductivityDiv
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have E:(fun w=>q w*partialDeriv i a w)=ᶠ[𝓝 z]
        fun w=>q w*partialDeriv i f w-q w*partialDeriv i p w:=by
      filter_upwards [hU.mem_nhds hz] with w hw
      change q w*partialDeriv i (fun x=>f x-p x) w=_
      rw [partialDeriv_sub ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
        ((hp.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))]
      ring
    have H:partialDeriv i (fun w=>q w*partialDeriv i a w) z=
        partialDeriv i (fun w=>q w*partialDeriv i f w-q w*partialDeriv i p w) z:=by
      exact congrArg (fun L:E₂→L[ℝ]ℝ=>L (stdBasis i)) E.fderiv_eq
    rw [H,partialDeriv_sub ((hqs.mul (static_partial_smoothAt hfs i)).differentiableAt (by simp))
      ((hqs.mul (static_partial_smoothAt hps i)).differentiableAt (by simp))]
  have hdiva:conductivityDiv q a z= -Q z*q z/2:=by
    rw [hdivsub,hdivlog,hQ z hz,hdivp]
    ring
  refine ⟨?_,hdivp,hdiva⟩
  have H:=hdiva
  rw [static_conductivity_eq hqs has (hpos z hz)] at H
  apply (mul_left_cancel₀ (hpos z hz).ne')
  linear_combination H

/-- One-sided cutoff at the collapsed normal coordinate. -/
def cornerEdgeCutoff (n:ℕ)(d:ℝ):ℝ :=
  Real.smoothTransition (cornerAngularScale n*d-1)

theorem cornerEdgeCutoff_smooth (n:ℕ):ContDiff ℝ ∞ (cornerEdgeCutoff n):=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem cornerEdgeCutoff_deriv (n:ℕ)(d:ℝ):
    deriv (cornerEdgeCutoff n) d=cornerAngularScale n*deriv Real.smoothTransition (cornerAngularScale n*d-1):=by
  let k:=cornerAngularScale n
  have h:HasDerivAt (fun x:ℝ=>k*x-1) k d:=by simpa using ((hasDerivAt_id d).const_mul k).sub_const (1:ℝ)
  have D:=((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) (k*d-1)).hasDerivAt.comp d h
  have H:=D.deriv
  change deriv (cornerEdgeCutoff n) d=_ at H
  simpa only [Function.comp_apply,k,mul_comm] using H

private theorem cornerEdgeCutoff_eventually {d:ℝ}(hd:0<d):
    ∀ᶠ n in atTop,cornerEdgeCutoff n d=1∧deriv (cornerEdgeCutoff n) d=0:=by
  filter_upwards [cornerAngularScale_tendsto.eventually (eventually_gt_atTop (2/d))] with n hn
  have H:1<cornerAngularScale n*d-1:=by linarith [(div_lt_iff₀ hd).mp hn]
  exact ⟨Real.smoothTransition.one_of_one_le H.le,by
    rw [cornerEdgeCutoff_deriv,smoothTransition_deriv_zero_outside (fun h=>not_lt_of_ge h.2 H),mul_zero]⟩

/-- The actual vanishing normal coordinate absorbs the large derivative. -/
theorem cornerEdgeCutoff_weighted_deriv_bound:
    ∃C≥0,∀n:ℕ,∀d:ℝ,0≤d→ |d*deriv (cornerEdgeCutoff n) d|≤C:=by
  obtain ⟨M,hM,hD⟩:=exists_bound_deriv_smoothTransition
  refine ⟨2*M,by positivity,?_⟩
  intro n d hd
  have hk:=cornerAngularScale_pos n
  rw [cornerEdgeCutoff_deriv]
  by_cases H:cornerAngularScale n*d-1∈Icc (0:ℝ) 1
  · rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_pos hk]
    have Hk:d*cornerAngularScale n≤2:=by linarith [H.2,mul_comm d (cornerAngularScale n)]
    rw [←mul_assoc]
    exact mul_le_mul Hk (hD _) (abs_nonneg _) (by norm_num)
  · rw [smoothTransition_deriv_zero_outside H,mul_zero,mul_zero,abs_zero]
    positivity

private def edgeTest (n:ℕ)(φ:E₂→ℝ)(z:E₂):ℝ:=cornerEdgeCutoff n (z 1)*φ z

private theorem edgeTest_smooth (n:ℕ){φ:E₂→ℝ}(hs:ContDiff ℝ ∞ φ):
    ContDiff ℝ ∞ (edgeTest n φ):=by
  change ContDiff ℝ ∞ (fun z:E₂=>cornerEdgeCutoff n (z 1)*φ z)
  exact ((cornerEdgeCutoff_smooth n).comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff).mul hs

private theorem edgeTest_support_subset (n:ℕ)(φ:E₂→ℝ):
    tsupport (edgeTest n φ)⊆tsupport φ∩{z:E₂|(cornerAngularScale n)⁻¹≤z 1}:=by
  apply closure_minimal
  · intro z hz
    change edgeTest n φ z≠0 at hz
    refine ⟨subset_closure (show φ z≠0 by intro h;exact hz (by simp [edgeTest,h])),?_⟩
    change (cornerAngularScale n)⁻¹≤z 1
    by_contra! H
    have harg:cornerAngularScale n*z 1-1≤0:=by
      have J:=mul_le_mul_of_nonneg_left H.le (cornerAngularScale_pos n).le
      rw [mul_inv_cancel₀ (cornerAngularScale_pos n).ne'] at J
      linarith
    exact hz (by unfold edgeTest cornerEdgeCutoff;rw [Real.smoothTransition.zero_of_nonpos harg,zero_mul])
  · exact isClosed_closure.inter (isClosed_le continuous_const (EuclideanSpace.proj (1:Fin 2)).continuous)

private theorem edgeTest_isSmoothTest {r:ℝ}{φ:E₂→ℝ}
    (hφ:IsSmoothTestOn (nativeCornerStrip (-r) r) φ)(n:ℕ):
    IsSmoothTestOn (nativeCornerStrip 0 r) (edgeTest n φ):=by
  have H:=edgeTest_support_subset n φ
  refine ⟨edgeTest_smooth n hφ.1,hφ.2.1.of_isClosed_subset isClosed_closure
    (H.trans inter_subset_left),?_⟩
  intro z hz
  exact ⟨(inv_pos.mpr (cornerAngularScale_pos n)).trans_le (H hz).2,(hφ.2.2 (H hz).1).2⟩

private theorem edgeTest_partial {φ:E₂→ℝ}(hs:ContDiff ℝ ∞ φ)(n:ℕ)(i:Fin 2)(z:E₂):
    partialDeriv i (edgeTest n φ) z=cornerEdgeCutoff n (z 1)*partialDeriv i φ z+
      (if i=1 then deriv (cornerEdgeCutoff n) (z 1)*φ z else 0):=by
  let k:=cornerEdgeCutoff n
  let P:E₂→L[ℝ]ℝ:=EuclideanSpace.proj (1:Fin 2)
  have hk:ContDiff ℝ ∞ k:=cornerEdgeCutoff_smooth n
  have hcoord:DifferentiableAt ℝ (fun z:E₂=>k (z 1)) z:=by
    change DifferentiableAt ℝ (k∘P) z
    exact (hk.differentiable (by simp) (P z)).comp z P.differentiableAt
  have hD:partialDeriv i (fun z:E₂=>k (z 1)) z=
      if i=1 then deriv k (z 1) else 0:=by
    change fderiv ℝ (k∘P) z (stdBasis i)=_
    rw [fderiv_comp z (hk.differentiable (by simp) (P z)) P.differentiableAt,P.fderiv]
    have E:P (stdBasis i)=if i=1 then 1 else 0:=by
      simp [P,stdBasis,PiLp.single_apply,eq_comm]
    rw [ContinuousLinearMap.comp_apply,E]
    split
    · rfl
    · exact map_zero _
  unfold edgeTest
  rw [partialDeriv_mul hcoord (hs.differentiable (by simp) z),hD]
  split <;> ring

/-- Pointwise weighted coordinate Green pairing. -/
def cornerWeightedGradientPair (q h φ:E₂→ℝ)(z:E₂):ℝ :=
  q z*(partialDeriv 0 h z*partialDeriv 0 φ z+partialDeriv 1 h z*partialDeriv 1 φ z)

private theorem compact_conductivity_green {U:Set E₂}(hU:IsOpen U)
    {q h Q φ:E₂→ℝ}(hq:ContDiffOn ℝ ∞ q U)(hh:ContDiffOn ℝ ∞ h U)
    (hEq:∀z∈U,conductivityDiv q h z= -Q z*q z/2)
    (hφ:IsSmoothTestOn U φ):
    (∫z,cornerWeightedGradientPair q h φ z)=∫z,Q z*q z*φ z/2:=by
  let K:=tsupport φ
  let F(i:Fin 2):E₂→ℝ:=fun z=>q z*partialDeriv i h z
  have hFlux(i:Fin 2):ContDiffOn ℝ ∞ (F i) U:=hq.mul
    ((hh.fderiv_of_isOpen hU (m:=∞) (by simp)).clm_apply contDiffOn_const)
  have H(i:Fin 2):
      Integrable (fun z=>F i z*partialDeriv i φ z) volume∧
      Integrable (fun z=>partialDeriv i (F i) z*φ z) volume∧
      (∫z,F i z*partialDeriv i φ z)= -(∫z,partialDeriv i (F i) z*φ z):=by
    obtain ⟨w,hw,_,he⟩:=exists_compact_smooth_extension hφ.2.1 hU hφ.2.2
      (fun z hz=>(hFlux i).contDiffAt (hU.mem_nhds hz))
    have E(z:E₂):F i z*partialDeriv i φ z=w z*partialDeriv i φ z:=by
      by_cases hz:z∈K
      · rw [(he z hz).eq_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport
          (fun h=>hz (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ i h)),mul_zero,mul_zero]
    have D(z:E₂):partialDeriv i (F i) z*φ z=partialDeriv i w z*φ z:=by
      by_cases hz:z∈K
      · unfold partialDeriv
        rw [(he z hz).fderiv_eq]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
    have I1:Integrable (fun z=>w z*partialDeriv i φ z) volume:=
      (hw.continuous.mul (hφ.continuous_partialDeriv i)).integrable_of_hasCompactSupport
        (hφ.hasCompactSupport_partialDeriv i).mul_left
    have I2:Integrable (fun z=>partialDeriv i w z*φ z) volume:=
      ((partialDeriv_smooth hw i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
    refine ⟨I1.congr (Eventually.of_forall fun z=>(E z).symm),
      I2.congr (Eventually.of_forall fun z=>(D z).symm),?_⟩
    rw [integral_congr_ae (Eventually.of_forall E),integral_congr_ae (Eventually.of_forall D)]
    exact (show IsC1TestOn U φ from ⟨hφ.contDiff_one,hφ.2.1,hφ.2.2⟩).integral_mul_fderiv
      (μ:=volume) (hw.of_le (by simp)) (stdBasis i)
  have E:(fun z=>cornerWeightedGradientPair q h φ z)=
      fun z=>F 0 z*partialDeriv 0 φ z+F 1 z*partialDeriv 1 φ z:=by
    funext z;unfold cornerWeightedGradientPair F;ring
  have D:(fun z=>Q z*q z*φ z/2)=
      fun z=> -(partialDeriv 0 (F 0) z*φ z+partialDeriv 1 (F 1) z*φ z):=by
    funext z
    by_cases hz:z∈K
    · have J:=hEq z (hφ.2.2 hz)
      change (∑i:Fin 2,partialDeriv i (F i) z)=_ at J
      rw [Fin.sum_univ_two] at J
      linear_combination φ z*J
    · rw [image_eq_zero_of_notMem_tsupport hz]
      ring
  rw [E,D,integral_add (H 0).1 (H 1).1,integral_neg,integral_add (H 0).2.1 (H 1).2.1,(H 0).2.2,(H 1).2.2]
  ring

private theorem edge_restrict_support {r:ℝ}{φ:E₂→ℝ}{f:E₂→ℝ}
    (hz:∀z∉tsupport φ,f z=0):
    (∫z in nativeCornerStrip 0 r∩tsupport φ,f z)=∫z in nativeCornerStrip 0 r,f z:=by
  have he:(volume:Measure E₂).restrict (nativeCornerStrip 0 r∩tsupport φ)=
      (volume.restrict (nativeCornerStrip 0 r)).restrict (tsupport φ):=by
    rw [Measure.restrict_restrict (show MeasurableSet (tsupport φ) from isClosed_closure.measurableSet),inter_comm]
  change (∫z,f z ∂(volume:Measure E₂).restrict (nativeCornerStrip 0 r∩tsupport φ))=_
  rw [he]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

/-- Weak equation for actual compact tests which are allowed to cross
the lower edge. Both integrability hypotheses are on the actual
intersection with the compact test support. The cutoff proves this
identity without asserting an extension or a boundary trace for h. -/
theorem cornerStatic_weighted_edge_weak {r C:ℝ}(_hr:0<r)(hC:0≤C)
    {q h Q φ:E₂→ℝ}
    (hq:ContDiffOn ℝ ∞ q (nativeCornerStrip 0 r))
    (hh:ContDiffOn ℝ ∞ h (nativeCornerStrip 0 r))
    (hb:∀z∈nativeCornerStrip 0 r,0≤q z∧q z≤C*z 1)
    (hEq:∀z∈nativeCornerStrip 0 r,conductivityDiv q h z= -Q z*q z/2)
    (hφ:IsSmoothTestOn (nativeCornerStrip (-r) r) φ)
    (hgrad:IntegrableOn (fun z=>‖planarGradient h z‖)
      (nativeCornerStrip 0 r∩tsupport φ) volume)
    (hQ:IntegrableOn (fun z=>Q z*q z*φ z/2)
      (nativeCornerStrip 0 r∩tsupport φ) volume):
    IntegrableOn (cornerWeightedGradientPair q h φ) (nativeCornerStrip 0 r) volume∧
    (∫z in nativeCornerStrip 0 r,cornerWeightedGradientPair q h φ z)=
      ∫z in nativeCornerStrip 0 r,Q z*q z*φ z/2:=by
  let U:=nativeCornerStrip 0 r
  let K:=U∩tsupport φ
  let μ:=volume.restrict K
  let A:=cornerWeightedGradientPair q h φ
  let B:=fun z=>Q z*q z*φ z/2
  let G:=fun z=>‖planarGradient h z‖
  let E(n:ℕ)(z:E₂):ℝ:=q z*partialDeriv 1 h z*φ z*deriv (cornerEdgeCutoff n) (z 1)
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hKm:MeasurableSet K:=hU.measurableSet.inter isClosed_closure.measurableSet
  have hKU:K⊆U:=inter_subset_left
  have hKφ:K⊆tsupport φ:=inter_subset_right
  have hgrad':Integrable G μ:=hgrad
  have hB':Integrable B μ:=hQ
  obtain ⟨M,hM⟩:=hφ.2.1.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨M0,hM0⟩:=hφ.2.1.exists_bound_of_continuousOn (hφ.continuous_partialDeriv 0).continuousOn
  obtain ⟨M1,hM1⟩:=hφ.2.1.exists_bound_of_continuousOn (hφ.continuous_partialDeriv 1).continuousOn
  let D:=|M|+|M0|+|M1|+1
  have hD:0≤D:=by dsimp [D]; positivity
  have hφb(z:E₂)(hz:z∈K):|φ z|≤D:=
    (show |φ z|≤M by simpa only [Real.norm_eq_abs] using hM z (hKφ hz)).trans (by dsimp [D];linarith [le_abs_self M,abs_nonneg M0,abs_nonneg M1])
  have hφd(i:Fin 2)(z:E₂)(hz:z∈K):|partialDeriv i φ z|≤D:=by
    fin_cases i
    · exact (show |partialDeriv 0 φ z|≤M0 by simpa only [Real.norm_eq_abs] using hM0 z (hKφ hz)).trans
        (by dsimp [D];linarith [le_abs_self M0,abs_nonneg M,abs_nonneg M1])
    · exact (show |partialDeriv 1 φ z|≤M1 by simpa only [Real.norm_eq_abs] using hM1 z (hKφ hz)).trans
        (by dsimp [D];linarith [le_abs_self M1,abs_nonneg M,abs_nonneg M0])
  have hhd(i:Fin 2)(z:E₂):|partialDeriv i h z|≤G z:=
    microscopic_coordinate_abs_le (planarGradient h z) i
  have hpart(i:Fin 2):ContinuousOn (partialDeriv i h) U:=
    (((hh.fderiv_of_isOpen hU (m:=∞) (by simp)).clm_apply contDiffOn_const)).continuousOn
  have hAc:ContinuousOn A K:=by
    apply ContinuousOn.mono _ hKU
    exact hq.continuousOn.mul (((hpart 0).mul (hφ.continuous_partialDeriv 0).continuousOn).add
      ((hpart 1).mul (hφ.continuous_partialDeriv 1).continuousOn))
  have hAi:Integrable A μ:=by
    apply (hgrad'.const_mul (2*C*r*D)).mono' (hAc.aestronglyMeasurable hKm)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hKm] with z hz
    have H:=hb z (hKU hz)
    have Hq:q z≤C*r:=H.2.trans (mul_le_mul_of_nonneg_left (hKU hz).2.le hC)
    have h0:=mul_le_mul (hhd 0 z) (hφd 0 z hz) (abs_nonneg _) (norm_nonneg _)
    have h1:=mul_le_mul (hhd 1 z) (hφd 1 z hz) (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs,show A z=q z*(partialDeriv 0 h z*partialDeriv 0 φ z+partialDeriv 1 h z*partialDeriv 1 φ z) from rfl,
      abs_mul,abs_of_nonneg H.1]
    calc
      _≤q z*(|partialDeriv 0 h z*partialDeriv 0 φ z|+|partialDeriv 1 h z*partialDeriv 1 φ z|):=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) H.1
      _≤q z*(G z*D+G z*D):=mul_le_mul_of_nonneg_left (by rw [abs_mul,abs_mul];exact add_le_add h0 h1) H.1
      _≤(2*C*r*D)*G z:=by
        have J:=mul_le_mul_of_nonneg_right Hq (show 0≤G z*D+G z*D by positivity)
        calc _≤(C*r)*(G z*D+G z*D):=J
             _=_:=by ring
  obtain ⟨L,hL,HL⟩:=cornerEdgeCutoff_weighted_deriv_bound
  have hEc(n:ℕ):AEStronglyMeasurable (E n) μ:=by
    apply ContinuousOn.aestronglyMeasurable _ hKm
    apply ContinuousOn.mono _ hKU
    exact (((hq.continuousOn.mul (hpart 1)).mul hφ.continuous.continuousOn).mul
      (((cornerEdgeCutoff_smooth n).continuous_deriv (by simp)).comp (EuclideanSpace.proj (1:Fin 2)).continuous).continuousOn)
  have hEb(n:ℕ):∀ᵐ z ∂μ,‖E n z‖≤C*L*D*G z:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hKm] with z hz
    have H:=hb z (hKU hz)
    have hd:0≤z 1:=(hKU hz).1.le
    have HB: q z*|deriv (cornerEdgeCutoff n) (z 1)|≤C*L:=by
      calc
        _≤C*z 1*|deriv (cornerEdgeCutoff n) (z 1)|:=
          mul_le_mul_of_nonneg_right H.2 (abs_nonneg _)
        _=C*|z 1*deriv (cornerEdgeCutoff n) (z 1)|:=by rw [abs_mul,abs_of_nonneg hd];ring
        _≤C*L:=mul_le_mul_of_nonneg_left (HL n _ hd) hC
    rw [Real.norm_eq_abs,show E n z=q z*partialDeriv 1 h z*φ z*deriv (cornerEdgeCutoff n) (z 1) from rfl,
      abs_mul,abs_mul,abs_mul,abs_of_nonneg H.1]
    calc
      _=(q z*|deriv (cornerEdgeCutoff n) (z 1)|) * |partialDeriv 1 h z| * |φ z|:=by ring
      _≤(C*L)*G z*D:=mul_le_mul
        (mul_le_mul HB (hhd 1 z) (abs_nonneg _) (by positivity))
        (hφb z hz) (abs_nonneg _) (by positivity)
      _=_:=by ring
  have hEi(n:ℕ):Integrable (E n) μ:=(hgrad'.const_mul (C*L*D)).mono' (hEc n) (hEb n)
  have hElim:Tendsto (fun n=>∫z,E n z ∂μ) atTop (𝓝 0):=by
    rw [←integral_zero (α:=E₂) (μ:=μ) (G:=ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun z=>C*L*D*G z)
    · exact hEc
    · exact hgrad'.const_mul _
    · exact hEb
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hKm] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [cornerEdgeCutoff_eventually (hKU hz).1] with n hn
      simp [E,hn.2]
  have cutlim {g:E₂→ℝ}(hg:Integrable g μ):
      Tendsto (fun n=>∫z,cornerEdgeCutoff n (z 1)*g z ∂μ) atTop (𝓝 (∫z,g z ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun z=>‖g z‖)
    · intro n
      exact (((cornerEdgeCutoff_smooth n).continuous.comp (EuclideanSpace.proj (1:Fin 2)).continuous).measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    · exact hg.norm
    · intro n
      filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs,show cornerEdgeCutoff n (z 1)=Real.smoothTransition (cornerAngularScale n*z 1-1) from rfl,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hKm] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [cornerEdgeCutoff_eventually (hKU hz).1] with n hn
      rw [hn.1,one_mul]
  have hcutI(n:ℕ):Integrable (fun z=>cornerEdgeCutoff n (z 1)*A z) μ:=by
    apply hAi.norm.mono' (((cornerEdgeCutoff_smooth n).continuous.comp
      (EuclideanSpace.proj (1:Fin 2)).continuous).measurable.aestronglyMeasurable.mul hAi.aestronglyMeasurable)
    filter_upwards with z
    change ‖cornerEdgeCutoff n (z 1)*A z‖≤‖A z‖
    rw [norm_mul,Real.norm_eq_abs,show cornerEdgeCutoff n (z 1)=Real.smoothTransition (cornerAngularScale n*z 1-1) from rfl,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have H(n:ℕ):
      (∫z,cornerEdgeCutoff n (z 1)*A z ∂μ)+(∫z,E n z ∂μ)=
      ∫z,cornerEdgeCutoff n (z 1)*B z ∂μ:=by
    have hψ:=edgeTest_isSmoothTest hφ n
    have hsub:tsupport (edgeTest n φ)⊆K:=
      fun z hz=>⟨hψ.2.2 hz,(edgeTest_support_subset n φ hz).1⟩
    have H:=compact_conductivity_green hU hq hh hEq hψ
    have E1:(∫z in K,cornerWeightedGradientPair q h (edgeTest n φ) z)=
        ∫z,cornerWeightedGradientPair q h (edgeTest n φ) z:=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
        have hn:z∉tsupport (edgeTest n φ):=fun h=>hz (hsub h)
        unfold cornerWeightedGradientPair
        rw [image_eq_zero_of_notMem_tsupport (fun h=>hn (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport _ 0 h)),
          image_eq_zero_of_notMem_tsupport (fun h=>hn (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport _ 1 h))]
        ring
    have E2:(∫z in K,Q z*q z*edgeTest n φ z/2)=∫z,Q z*q z*edgeTest n φ z/2:=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
        rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hsub h))]
        ring
    have J1:(fun z=>cornerWeightedGradientPair q h (edgeTest n φ) z)=
        fun z=>cornerEdgeCutoff n (z 1)*A z+E n z:=by
      funext z
      unfold A E cornerWeightedGradientPair
      rw [edgeTest_partial hφ.1 n 0 z,edgeTest_partial hφ.1 n 1 z]
      simp only [show (0:Fin 2)≠1 by decide,ite_false,ite_true,add_zero]
      ring
    have J2:(fun z=>Q z*q z*edgeTest n φ z/2)=fun z=>cornerEdgeCutoff n (z 1)*B z:=by
      funext z;unfold edgeTest B;ring
    rw [←E1,←E2,J1,J2,integral_add (hcutI n) (hEi n)] at H
    exact H
  have Hlim:= (cutlim hAi).add hElim
  rw [add_zero] at Hlim
  have htarget:=tendsto_nhds_unique (Hlim.congr' (Eventually.of_forall H)) (cutlim hB')
  have Az:∀z∉tsupport φ,A z=0:=fun z hz=>by
    unfold A cornerWeightedGradientPair
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport _ 0 h)),
      image_eq_zero_of_notMem_tsupport (fun h=>hz (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport _ 1 h))]
    ring
  have Bz:∀z∉tsupport φ,B z=0:=fun z hz=>by unfold B;rw [image_eq_zero_of_notMem_tsupport hz];ring
  have hAiU:IntegrableOn A U volume:=by
    have J:(tsupport φ).indicator A=A:=by
      funext z
      by_cases hz:z∈tsupport φ
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz,Az z hz]
    have H:Integrable ((tsupport φ).indicator A) (volume.restrict U):=by
      apply (integrable_indicator_iff (show MeasurableSet (tsupport φ) from isClosed_closure.measurableSet)).mpr
      change Integrable A ((volume.restrict U).restrict (tsupport φ))
      rw [Measure.restrict_restrict (show MeasurableSet (tsupport φ) from isClosed_closure.measurableSet),inter_comm]
      exact hAi
    rwa [J] at H
  refine ⟨hAiU,?_⟩
  rw [←edge_restrict_support Az,←edge_restrict_support Bz]
  exact htarget

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
