/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenNeumannReflectionC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularEdgeWeak
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularEdgeWeak
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAngularCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEvenNeumannReflectionC1
import Mathlib.Tactic

/-! # Genuine weak Neumann even reflection

The even extension is C¹, has true zero normal derivative, and
is smooth off the seam. Compact tests are cut off in a shrinking
normal strip. The sole error term is the normal gradient times
the cutoff derivative. Its absolute integral tends to zero by
the actual first-jet Hölder modulus and the physical volume of
the thin rectangle. This proves a weak Poisson equation across
the seam with the genuine even source; higher regularity is
not assumed or concluded here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff Laplacian NNReal ENNReal BigOperators
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def neumannCut (n:ℕ)(d:ℝ):ℝ:=
  cornerEdgeCutoff n d+cornerEdgeCutoff n (-d)

private theorem neumannCut_smooth (n:ℕ):ContDiff ℝ ∞ (neumannCut n):=
  (cornerEdgeCutoff_smooth n).add ((cornerEdgeCutoff_smooth n).comp contDiff_id.neg)

private theorem neumannEdge_zero (n:ℕ){d:ℝ}(hd:d≤0):cornerEdgeCutoff n d=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  have H:=mul_nonpos_of_nonneg_of_nonpos (cornerAngularScale_pos n).le hd
  linarith

private theorem neumannCut_bounds (n:ℕ)(d:ℝ):0≤neumannCut n d∧neumannCut n d≤1:=by
  have H(t:ℝ):0≤cornerEdgeCutoff n t∧cornerEdgeCutoff n t≤1:=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  unfold neumannCut
  by_cases hd:0≤d
  · rw [neumannEdge_zero n (neg_nonpos.mpr hd),add_zero]
    exact H d
  · rw [neumannEdge_zero n (le_of_not_ge hd),zero_add]
    exact H (-d)

private theorem neumannCut_small (n:ℕ){d:ℝ}(hd:|d|<(cornerAngularScale n)⁻¹):
    neumannCut n d=0:=by
  have hk:=cornerAngularScale_pos n
  have E(t:ℝ)(ht:t<(cornerAngularScale n)⁻¹):cornerEdgeCutoff n t=0:=by
    apply Real.smoothTransition.zero_of_nonpos
    have J:=mul_le_mul_of_nonneg_left ht.le hk.le
    rw [mul_inv_cancel₀ hk.ne'] at J
    linarith
  rw [neumannCut,E d ((le_abs_self _).trans_lt hd),E (-d) ((neg_le_abs _).trans_lt hd),add_zero]

private theorem neumannCut_large (n:ℕ){d:ℝ}(hd:2/cornerAngularScale n≤|d|):
    neumannCut n d=1:=by
  have hk:=cornerAngularScale_pos n
  have E(t:ℝ)(ht:2/cornerAngularScale n≤t):cornerEdgeCutoff n t=1:=by
    apply Real.smoothTransition.one_of_one_le
    have J:2≤cornerAngularScale n*t:=by
      rw [mul_comm]
      exact (div_le_iff₀ hk).mp ht
    linarith
  unfold neumannCut
  by_cases h:0≤d
  · rw [neumannEdge_zero n (neg_nonpos.mpr h),add_zero,E d (by simpa [abs_of_nonneg h] using hd)]
  · have hn:d<0:=lt_of_not_ge h
    rw [neumannEdge_zero n hn.le,zero_add,E (-d) (by simpa [abs_of_neg hn] using hd)]

private theorem neumannCut_deriv_large (n:ℕ){d:ℝ}(hd:2/cornerAngularScale n<|d|):
    deriv (neumannCut n) d=0:=by
  have H:neumannCut n=ᶠ[𝓝 d](fun _=>1):=by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hd] with y hy
    exact neumannCut_large n hy.le
  rw [H.deriv_eq,deriv_const]

private theorem neumannCut_deriv_bound:
    ∃M≥0,∀n:ℕ,∀d:ℝ,|deriv (neumannCut n) d|≤2*M*cornerAngularScale n:=by
  obtain ⟨M,hM,hB⟩:=exists_bound_deriv_smoothTransition
  refine ⟨M,hM,?_⟩
  intro n d
  have hcd:=cornerEdgeCutoff_smooth n
  have hneg:=((hcd.differentiable (by simp) (-d)).hasDerivAt.comp d (hasDerivAt_id d).neg).deriv
  have he:deriv (fun t=>cornerEdgeCutoff n (-t)) d= -deriv (cornerEdgeCutoff n) (-d):=by
    simpa [Function.comp_def] using hneg
  unfold neumannCut
  rw [deriv_add (hcd.differentiable (by simp) d)
    ((hcd.comp contDiff_id.neg).differentiable (by simp) d),he]
  calc
    _≤|deriv (cornerEdgeCutoff n) d|+|deriv (cornerEdgeCutoff n) (-d)|:=abs_sub _ _
    _≤cornerAngularScale n*M+cornerAngularScale n*M:=by
      rw [cornerEdgeCutoff_deriv,cornerEdgeCutoff_deriv,abs_mul,abs_mul,abs_of_pos (cornerAngularScale_pos n)]
      gcongr <;> exact hB _
    _=_:=by ring

private def neumannCutTest (n:ℕ)(φ:E₂→ℝ)(z:E₂):ℝ:=neumannCut n (z 1)*φ z

private theorem neumannCutTest_isSmooth {U:Set E₂}{φ:E₂→ℝ}
    (hφ:IsSmoothTestOn U φ)(n:ℕ):
    IsSmoothTestOn (U∩{z:E₂|z 1≠0}) (neumannCutTest n φ):=by
  have hs:ContDiff ℝ ∞ (neumannCutTest n φ):=
    ((neumannCut_smooth n).comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff).mul hφ.1
  have hsub:tsupport (neumannCutTest n φ)⊆tsupport φ∩{z:E₂|(cornerAngularScale n)⁻¹≤|z 1|}:=by
    apply closure_minimal
    · intro z hz
      change neumannCutTest n φ z≠0 at hz
      refine ⟨subset_closure (show φ z≠0 by intro h;exact hz (by simp [neumannCutTest,h])),?_⟩
      change (cornerAngularScale n)⁻¹≤|z 1|
      by_contra! H
      exact hz (by rw [neumannCutTest,neumannCut_small n H,zero_mul])
    · exact isClosed_closure.inter (isClosed_le continuous_const
        ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.abs))
  refine ⟨hs,hφ.2.1.of_isClosed_subset isClosed_closure (hsub.trans inter_subset_left),?_⟩
  intro z hz
  exact ⟨hφ.2.2 (hsub hz).1,fun h0=>by
    have J:0<(cornerAngularScale n)⁻¹:=inv_pos.mpr (cornerAngularScale_pos n)
    have H: (cornerAngularScale n)⁻¹≤|z 1|:=(hsub hz).2
    rw [h0,abs_zero] at H
    linarith⟩

private theorem neumannCutTest_partial {φ:E₂→ℝ}(hs:ContDiff ℝ ∞ φ)(n:ℕ)(i:Fin 2)(z:E₂):
    partialDeriv i (neumannCutTest n φ) z=
      neumannCut n (z 1)*partialDeriv i φ z+
      (if i=1 then deriv (neumannCut n) (z 1)*φ z else 0):=by
  let k:=neumannCut n
  let P:E₂→L[ℝ]ℝ:=EuclideanSpace.proj (1:Fin 2)
  have hk:ContDiff ℝ ∞ k:=neumannCut_smooth n
  have hcoord:DifferentiableAt ℝ (fun z:E₂=>k (z 1)) z:=by
    change DifferentiableAt ℝ (k∘P) z
    exact (hk.differentiable (by simp) (P z)).comp z P.differentiableAt
  have hD:partialDeriv i (fun z:E₂=>k (z 1)) z=if i=1 then deriv k (z 1) else 0:=by
    change fderiv ℝ (k∘P) z (stdBasis i)=_
    rw [fderiv_comp z (hk.differentiable (by simp) (P z)) P.differentiableAt,P.fderiv]
    have E:P (stdBasis i)=if i=1 then 1 else 0:=by simp [P,stdBasis,PiLp.single_apply,eq_comm]
    rw [ContinuousLinearMap.comp_apply,E]
    split
    · rfl
    · exact map_zero _
  unfold neumannCutTest
  rw [partialDeriv_mul hcoord (hs.differentiable (by simp) z),hD]
  split <;> ring

private theorem neumannCut_mul_integrable {g:E₂→ℝ}(hg:Integrable g)(n:ℕ):
    Integrable (fun z=>neumannCut n (z 1)*g z):=by
  apply hg.norm.mono' (((neumannCut_smooth n).continuous.comp (EuclideanSpace.proj (1:Fin 2)).continuous).measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (neumannCut_bounds n _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (neumannCut_bounds n _).2

private theorem neumannCut_mul_tendsto {g:E₂→ℝ}(hg:Integrable g):
    Tendsto (fun n=>∫z,neumannCut n (z 1)*g z) atTop (𝓝 (∫z,g z)):=by
  apply tendsto_integral_of_dominated_convergence (fun z=>‖g z‖)
  · exact fun n=>(neumannCut_mul_integrable hg n).aestronglyMeasurable
  · exact hg.norm
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (neumannCut_bounds n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (neumannCut_bounds n _).2
  · filter_upwards [ae_corner_angle_ne 0] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [cornerAngularScale_tendsto.eventually (eventually_gt_atTop (2/|z 1|))] with n hn
    rw [neumannCut_large n ((div_le_iff₀ (cornerAngularScale_pos n)).mpr
      (by have J:0<|z 1|:=abs_pos.mpr hz;linarith [(div_lt_iff₀ J).mp hn])),
      one_mul]

private theorem neumann_compact_integrable {K:Set E₂}(hK:IsCompact K)
    {g:E₂→ℝ}(hg:ContinuousOn g K)(hzero:∀z∉K,g z=0):Integrable g:=by
  have E:K.indicator g=g:=by funext z;by_cases hz:z∈K <;> simp [hz,hzero]
  rw [←E,integrable_indicator_iff hK.measurableSet]
  exact hg.integrableOn_compact hK

private theorem neumann_rect_volume (s R a:ℝ)(hR:0≤R)(ha:0≤a):
    (volume:Measure E₂).real (cornerPackedRect (s-R) (s+R) (-a) a)=4*R*a:=by
  let K:Set OrbitPlane:=Icc (s-R) (s+R)×ˢ Icc (-a) a
  have hm:MeasurableSet K:=measurableSet_Icc.prod measurableSet_Icc
  change volume.real (euclideanPlane ⁻¹' K)=_
  rw [measureReal_def,euclideanPlane_measurePreserving.measure_preimage hm.nullMeasurableSet]
  unfold K
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith:0≤s+R-(s-R)),
    ENNReal.toReal_ofReal (by linarith:0≤a-(-a))]
  ring

private theorem neumann_axis_projection_ball (s R:ℝ){z:E₂}
    (hz:z∈closedBall (microscopicEuclidean (s,0)) R):
    microscopicEuclidean (z 0,0)∈closedBall (microscopicEuclidean (s,0)) R:=by
  let o:=microscopicEuclidean (s,0)
  have hnorm:‖microscopicEuclidean (z 0,0)-o‖≤‖z-o‖:=by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two,Real.norm_eq_abs]
    have E0:(microscopicEuclidean (z 0,0)-o) 0=(z-o) 0:=rfl
    have E1:(microscopicEuclidean (z 0,0)-o) 1=0:=by simp [o,microscopicEuclidean]
    rw [E0,E1,abs_zero,zero_pow (by norm_num:2≠0),add_zero]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact (show dist (microscopicEuclidean (z 0,0)) o≤dist z o by simpa only [dist_eq_norm] using hnorm).trans hz

private theorem neumann_projection_distance (z:E₂):dist z (microscopicEuclidean (z 0,0))=|z 1|:=by
  rw [dist_eq_norm,show z-microscopicEuclidean (z 0,0)=(z 1)•stdBasis 1 by
    ext i;fin_cases i <;> simp [stdBasis,microscopicEuclidean,EuclideanSpace.single],
    norm_smul,Real.norm_eq_abs,norm_stdBasis,mul_one]

/-- The true normal gradient cutoff term vanishes in ordinary
integral. The support is the physical strip |d|≤2/k and its area
bound is exact. -/
private theorem neumann_error_tendsto {R s:ℝ}(hR:0<R)
    (u φ:E₂→ℝ)(hφ:IsSmoothTestOn (ball (microscopicEuclidean (s,0)) R) φ)
    {α K:ℝ≥0}(hα:0<α)
    (hH:HolderOnWith K α (fderiv ℝ u) (closedBall (microscopicEuclidean (s,0)) R))
    (hN:∀z:E₂,z 1=0→z∈closedBall (microscopicEuclidean (s,0)) R→partialDeriv 1 u z=0)
    (hC:ContDiffOn ℝ 1 u (ball (microscopicEuclidean (s,0)) R)):
    let E:=fun n:ℕ=>fun z:E₂=>deriv (neumannCut n) (z 1)*φ z*partialDeriv 1 u z
    (∀n,Integrable (E n))∧Tendsto (fun n=>∫z,E n z) atTop (𝓝 0):=by
  let o:=microscopicEuclidean (s,0)
  let B:=ball o R
  let T:=tsupport φ
  let E:=fun n:ℕ=>fun z:E₂=>deriv (neumannCut n) (z 1)*φ z*partialDeriv 1 u z
  have hT:IsCompact T:=hφ.2.1
  have hSub:T⊆B:=hφ.2.2
  have hpart:ContinuousOn (partialDeriv 1 u) B:=
    (hC.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hI(n:ℕ):Integrable (E n):=by
    apply neumann_compact_integrable hT
    · exact ((((neumannCut_smooth n).continuous_deriv (by simp)).comp
        (EuclideanSpace.proj (1:Fin 2)).continuous).continuousOn.mul hφ.continuous.continuousOn).mul (hpart.mono hSub)
    · intro z hz
      simp [E,image_eq_zero_of_notMem_tsupport hz]
  refine ⟨hI,?_⟩
  obtain ⟨M,hM,HM⟩:=neumannCut_deriv_bound
  obtain ⟨P0,HP0⟩:=hT.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let P:=max P0 0
  have hP:0≤P:=le_max_right _ _
  have hφb(z:E₂)(hz:z∈T):|φ z|≤P:=(Real.norm_eq_abs _ ▸ HP0 z hz).trans (le_max_left _ _)
  have hnormal(z:E₂)(hz:z∈T):|partialDeriv 1 u z|≤(K:ℝ)*|z 1|^(α:ℝ):=by
    have hzb:z∈closedBall o R:=ball_subset_closedBall (hSub hz)
    let a:=microscopicEuclidean (z 0,0)
    have ha:a∈closedBall o R:=neumann_axis_projection_ball s R hzb
    have H:=hH.dist_le hzb ha
    rw [dist_eq_norm,neumann_projection_distance] at H
    have hz0:partialDeriv 1 u a=0:=hN a rfl ha
    have J:|(fderiv ℝ u z-fderiv ℝ u a) (stdBasis 1)|=|partialDeriv 1 u z|:=by
      change |partialDeriv 1 u z-partialDeriv 1 u a|=_
      rw [hz0,sub_zero]
    rw [←J]
    exact ((fderiv ℝ u z-fderiv ℝ u a).le_opNorm (stdBasis 1)).trans (by rw [norm_stdBasis,mul_one];exact H)
  let C:=2*M*P*(K:ℝ)
  have hC0:0≤C:=by positivity
  have hErr(n:ℕ):|∫z,E n z|≤C*8*R*(2/cornerAngularScale n)^(α:ℝ):=by
    let k:=cornerAngularScale n
    let a:=2/k
    let Kthin:=cornerPackedRect (s-R) (s+R) (-a) a
    have hk:0<k:=cornerAngularScale_pos n
    have ha:0<a:=by dsimp [a];positivity
    let L:=C*k*a^(α:ℝ)
    have hL:0≤L:=by positivity
    have hK:IsCompact Kthin:=cornerPackedRect_compact ..
    have hKm:=hK.measurableSet
    have hpoint(z:E₂):|E n z|≤Kthin.indicator (fun _=>L) z:=by
      by_cases hz:z∈T
      · by_cases hd:a<|z 1|
        · rw [show E n z=0 by simp [E,neumannCut_deriv_large n hd],abs_zero]
          exact indicator_nonneg (fun _ _=>hL) _
        · have hzb:z∈closedBall o R:=ball_subset_closedBall (hSub hz)
          have J:=microscopic_coordinate_abs_le (z-o) 0
          have J0:|z 0-s|≤R:=by
            have Ee:(z-o) 0=z 0-s:=rfl
            rw [Ee] at J
            exact J.trans (mem_closedBall.mp hzb)
          have hzin:z∈Kthin:=by
            change z 0∈Icc (s-R) (s+R)∧z 1∈Icc (-a) a
            exact ⟨⟨by linarith [(abs_le.mp J0).1],by linarith [(abs_le.mp J0).2]⟩,abs_le.mp (le_of_not_gt hd)⟩
          rw [indicator_of_mem hzin,show E n z=deriv (neumannCut n) (z 1)*φ z*partialDeriv 1 u z from rfl,
            abs_mul,abs_mul]
          have H:=mul_le_mul (mul_le_mul (HM n (z 1)) (hφb z hz) (abs_nonneg _) (by positivity))
            (hnormal z hz) (abs_nonneg _) (by positivity)
          calc
            _≤(2*M*k)*P*((K:ℝ)*|z 1|^(α:ℝ)):=H
            _≤(2*M*k)*P*((K:ℝ)*a^(α:ℝ)):=by
              gcongr
              exact le_of_not_gt hd
            _=L:=by unfold L C;ring
      · rw [show E n z=0 by simp [E,image_eq_zero_of_notMem_tsupport hz],abs_zero]
        exact indicator_nonneg (fun _ _=>hL) _
    have hDom:Integrable (Kthin.indicator (fun _:E₂=>L)):=
      (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
    have H:=integral_mono_ae (hI n).abs hDom (Eventually.of_forall hpoint)
    rw [integral_indicator hKm,setIntegral_const,smul_eq_mul,neumann_rect_volume s R a hR.le ha.le] at H
    calc
      _≤∫z,|E n z|:=abs_integral_le_integral_abs
      _≤(4*R*a)*L:=H
      _=_:=by unfold L a;field_simp [hk.ne'];ring
  have hkInv:Tendsto (fun n=>(2:ℝ)/cornerAngularScale n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp cornerAngularScale_tendsto).const_mul (2:ℝ)
  have H:= (Real.continuousAt_rpow_const 0 (α:ℝ) (Or.inr α.coe_nonneg)).tendsto.comp hkInv
  have hlim:Tendsto (fun n=>C*8*R*(2/cornerAngularScale n)^(α:ℝ)) atTop (𝓝 0):=by
    simpa [Function.comp_def,Real.zero_rpow (show (α:ℝ)≠0 from hα.ne')] using H.const_mul (C*8*R)
  exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using hErr n) hlim

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
