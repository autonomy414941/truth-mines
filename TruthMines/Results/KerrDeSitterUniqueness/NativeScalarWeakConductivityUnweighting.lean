/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityRellich
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic

/-! # Removing a positive C¹ scalar conductivity in an actual weak equation

Compact C¹ tests are approximated by genuine smooth compact tests on a
fixed larger compact subset of the open domain. Scalar and first derivative
convergence is uniform, using the normalized bump convolution estimate and
commutation with weak derivatives (Friedrichs approximation; see Hunter,
*Partial Differential Equations*, §1.9, Theorem 1.22).

Testing the weak conductivity equation against the actual quotient of
a smooth test by the positive coefficient gives the unweighted weak
Poisson equation. The source need only be locally integrable. This step
does not assert any additional regularity of the coefficient or source.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian NNReal ENNReal Pointwise
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

private theorem c1_partial_support {g:Euclidean n→ℝ} (i:Fin n):
    tsupport (partialDeriv i g)⊆tsupport g :=
  IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport g i

private theorem compact_test_uniform_mollify {g:Euclidean n→ℝ}
    (hg:Continuous g)(hc:HasCompactSupport g)
    (b:ℕ→ContDiffBump (0:Euclidean n))
    (hb:Tendsto (fun j=>(b j).rOut) atTop (𝓝 0)):
    TendstoUniformly (fun j=>mollify (b j) g) g atTop:=by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ,hδ,hgU⟩:=Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hg) (ε/2) (half_pos hε)
  filter_upwards [hb.eventually (eventually_lt_nhds hδ)] with j hj x
  have H:dist (mollify (b j) g x) (g x)≤ε/2:=by
    exact ContDiffBump.dist_normed_convolution_le (φ:=b j) (μ:=volume)
      hg.aestronglyMeasurable (fun y hy=>(hgU (mem_ball.mp hy |>.trans hj)).le)
  rw [dist_comm]
  exact H.trans_lt (half_lt_self hε)

/-- True compactly supported smooth test approximations of a C¹ test,
with a common compact support and uniform convergence of the functions
and their actual coordinate derivatives. -/
private theorem compact_C1_test_approx {Ω:Set (Euclidean n)}(hΩ:IsOpen Ω)
    {ψ:Euclidean n→ℝ}(hψ:IsC1TestOn Ω ψ):
    ∃ K:Set (Euclidean n), IsCompact K ∧ K⊆Ω ∧ tsupport ψ⊆K ∧
      ∃ η:ℕ→Euclidean n→ℝ, (∀j,IsSmoothTestOn Ω (η j)) ∧
        (∀j,tsupport (η j)⊆K) ∧ TendstoUniformly η ψ atTop ∧
        ∀ i:Fin n,TendstoUniformly (fun j=>partialDeriv i (η j))
          (partialDeriv i ψ) atTop:=by
  obtain ⟨δ,hδ,hδsub⟩:=exists_pos_closedBall_subset_of_isCompact_subset_isOpen
    hψ.2.1 hΩ hψ.2.2
  let K:=tsupport ψ+closedBall (0:Euclidean n) δ
  have hK:IsCompact K:=IsCompact.add (show IsCompact (tsupport ψ) from hψ.2.1) (isCompact_closedBall _ _)
  have hKΩ:K⊆Ω:=by
    rintro x ⟨y,hy,t,ht,rfl⟩
    apply hδsub y hy
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,dist_zero_right,sub_zero] using ht
  have hψK:tsupport ψ⊆K:=by
    intro x hx
    change x∈tsupport ψ+closedBall (0:Euclidean n) δ
    simpa only [add_zero] using Set.add_mem_add hx (mem_closedBall_self (x:=(0:Euclidean n)) hδ.le)
  let b(j:ℕ):ContDiffBump (0:Euclidean n):=stdMollifier (δ/((j:ℝ)+2)) (by positivity)
  have hb(j:ℕ):(b j).rOut≤δ:=by
    change δ/((j:ℝ)+2)≤δ
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 1≤(j:ℝ)+2)
  have ht:Tendsto (fun j=>(b j).rOut) atTop (𝓝 0):=by
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let η(j:ℕ):Euclidean n→ℝ:=mollify (b j) ψ
  have hηs(j:ℕ):ContDiff ℝ ∞ (η j):=mollify_contDiff _ hψ.1.continuous.locallyIntegrable
  have hηK(j:ℕ):tsupport (η j)⊆K:=by
    apply (mollify_tsupport_subset (b j) hψ.2.1
      (fun x hx=>image_eq_zero_of_notMem_tsupport hx)).trans
    exact add_subset_add Subset.rfl (closedBall_subset_closedBall (hb j))
  refine ⟨K,hK,hKΩ,hψK,η,fun j=>⟨hηs j,hK.of_isClosed_subset isClosed_closure (hηK j),
    (hηK j).trans hKΩ⟩,hηK,compact_test_uniform_mollify hψ.1.continuous hψ.2.1 b ht,?_⟩
  intro i
  have E(j:ℕ):partialDeriv i (η j)=mollify (b j) (partialDeriv i ψ):=by
    funext x
    have H:=mollify_partialDeriv_eq (b j)
      (HasWeakPartialDerivOn.of_contDiff (U:=univ) hψ.1 i)
        (by simpa using hψ.1.continuous.locallyIntegrable) (x:=x) (subset_univ _)
    simpa [η] using H
  simp_rw [E]
  exact compact_test_uniform_mollify (hψ.continuous_fderiv_apply (stdBasis i))
    (hψ.2.1.fderiv_apply ℝ (stdBasis i)) b ht

private theorem compact_pair_integrable {K:Set (Euclidean n)}{b g:Euclidean n→ℝ}
    (hK:IsCompact K)(hb:IntegrableOn b K)(hg:Continuous g)(hs:tsupport g⊆K):
    Integrable (fun x=>b x*g x) volume:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hg.continuousOn
  have hI:IntegrableOn (fun x=>b x*g x) K:=by
    have H:=hb.bdd_mul hg.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx;exact hC x hx)
    exact H.congr (Eventually.of_forall fun x=>mul_comm _ _)
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hI
  intro x hx
  by_contra hn
  exact hx (by change b x*g x=0; rw [image_eq_zero_of_notMem_tsupport (fun h=>hn (hs h)),mul_zero])

private theorem compact_pair_tendsto {K:Set (Euclidean n)}(hK:IsCompact K)
    {b g:Euclidean n→ℝ}{v:ℕ→Euclidean n→ℝ}(hb:IntegrableOn b K)
    (hg:Continuous g)(hv:∀j,Continuous (v j))
    (hgs:tsupport g⊆K)(hvs:∀j,tsupport (v j)⊆K)
    (hlim:TendstoUniformly v g atTop):
    Tendsto (fun j=>∫x,b x*v j x) atTop (𝓝 (∫x,b x*g x)):=by
  have E(j:ℕ):(∫x,b x*v j x)=∫x in K,b x*v j x:=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
      rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hvs j h)),mul_zero])).symm
  have Eg:(∫x,b x*g x)=∫x in K,b x*g x:=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
      rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hgs h)),mul_zero])).symm
  simp_rw [E]
  rw [Eg]
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hg.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>(max C 0+1)*‖b x‖)
  · exact Eventually.of_forall fun j=>hb.aestronglyMeasurable.mul (hv j).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp hlim 1 one_pos] with j hj
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have H:=hj x
    rw [Real.dist_eq] at H
    rw [norm_mul,mul_comm (max C 0+1)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have H0:‖g x‖≤max C 0:=(hC x hx).trans (le_max_left C 0)
    rw [Real.norm_eq_abs] at H0 ⊢
    linarith [abs_sub_abs_le_abs_sub (v j x) (g x),abs_sub_comm (v j x) (g x)]
  · exact hb.norm.const_mul (max C 0+1)
  · filter_upwards with x
    exact tendsto_const_nhds.mul (hlim.tendsto_at x)

private theorem actual_local_partial_continuous {Ω:Set (Euclidean n)}(hΩ:IsOpen Ω)
    {u:Euclidean n→ℝ}(hu:ContDiffOn ℝ 1 u Ω)(i:Fin n):
    ContinuousOn (partialDeriv i u) Ω:=by
  intro x hx
  exact (((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m:=0) (by simp)).clm_apply
    contDiffAt_const).continuousAt.continuousWithinAt

/-- The genuine scalar conductivity weak test identity extends from
smooth tests to compact C¹ tests. Only local L¹ flux/source is used. -/
private theorem scalar_weak_identity_C1 {Ω:Set (Euclidean n)}(hΩ:IsOpen Ω)
    (v:Fin n→Euclidean n→ℝ)(F:Euclidean n→ℝ)
    (hv:∀i,∀K,IsCompact K→K⊆Ω→IntegrableOn (v i) K)
    (hF:LocallyIntegrableOn F Ω volume)
    (hw:∀φ,IsSmoothTestOn Ω φ→
      (∑i:Fin n,∫x,v i x*partialDeriv i φ x)=∫x,F x*φ x):
    ∀ψ,IsC1TestOn Ω ψ→
      (∑i:Fin n,∫x,v i x*partialDeriv i ψ x)=∫x,F x*ψ x:=by
  intro ψ hψ
  obtain ⟨K,hK,hKU,hψK,η,hη,hηK,hlim,hDlim⟩:=compact_C1_test_approx hΩ hψ
  have hL:=tendsto_finsetSum (Finset.univ:Finset (Fin n)) (fun i _=>
    compact_pair_tendsto hK (hv i K hK hKU)
      (hψ.continuous_fderiv_apply (stdBasis i))
      (fun j=>(hη j).continuous_partialDeriv i)
      ((c1_partial_support i).trans hψK) (fun j=>(c1_partial_support i).trans (hηK j))
      (hDlim i))
  have hR:=compact_pair_tendsto hK (hF.integrableOn_compact_subset hKU hK)
    hψ.1.continuous (fun j=>(hη j).continuous) hψK hηK hlim
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun j=>(hw (η j) (hη j)).symm))

/-- A positive scalar C¹ conductivity can be removed from the actual
native weak divergence equation. The weak gradient and the classical
gradient are required to agree almost everywhere, and the forcing is
only assumed locally integrable. The convention is
`-div(a Du)=F`, hence `Δu= -F/a - Da·Du/a` in the weak sense. -/
theorem scalar_conductivity_weak_poisson {Ω:Set (Euclidean n)}(hΩ:IsOpen Ω)
    (a u F:Euclidean n→ℝ)(ha:ContDiffOn ℝ 1 a Ω)(hu:ContDiffOn ℝ 1 u Ω)
    (hpos:∀x∈Ω,0<a x)(hF:LocallyIntegrableOn F Ω volume)
    (gu:Fin n→Euclidean n→ℝ)
    (hgu:∀i,gu i=ᵐ[volume.restrict Ω] partialDeriv i u)
    (hw:(scalarConductivityOperator a).IsWeakSolutionWithGradOn Ω F u gu):
    ∀φ,IsSmoothTestOn Ω φ→
      (∫x,u x*Laplacian.laplacian φ x)=
        ∫x,(-F x/a x-∑i:Fin n,partialDeriv i a x*partialDeriv i u x/a x)*φ x:=by
  let v(i:Fin n)(x:Euclidean n):=a x*partialDeriv i u x
  have hv(i:Fin n):ContinuousOn (v i) Ω:=ha.continuousOn.mul
    (actual_local_partial_continuous hΩ hu i)
  have hvI(i:Fin n)(K:Set (Euclidean n))(hK:IsCompact K)(hKU:K⊆Ω):
      IntegrableOn (v i) K:=(hv i |>.mono hKU).integrableOn_compact hK
  have hw0(φ:Euclidean n→ℝ)(hφ:IsSmoothTestOn Ω φ):
      (∑i:Fin n,∫x,v i x*partialDeriv i φ x)=∫x,F x*φ x:=by
    have HE: (scalarConductivityOperator a).bilinearFormOn Ω u gu φ
        (fun j=>partialDeriv j φ)=∫x in Ω,∑i:Fin n,v i x*partialDeriv i φ x:=by
      unfold DivergenceEllipticOp.bilinearFormOn
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 hgu] with x hx
      have E:∀i,gu i x=partialDeriv i u x:=hx
      unfold scalarConductivityOperator DivergenceEllipticOp.bilinearIntegrand
      simp only [zero_mul,Finset.sum_const_zero,add_zero,E]
      apply Finset.sum_congr rfl
      intro i _
      simp [v,ite_mul]
    have H:=(hw.2 φ hφ).2.2
    rw [HE] at H
    have hI(i:Fin n):Integrable (fun x=>v i x*partialDeriv i φ x) volume:=
      compact_pair_integrable hφ.2.1 (hvI i _ hφ.2.1 hφ.2.2)
        (hφ.continuous_partialDeriv i) (c1_partial_support i)
    rw [integral_finsetSum _ (fun i _=>(hI i).integrableOn)] at H
    simpa only [hφ.integral_mul_partialDeriv_eq,hφ.integral_restrict_eq] using H
  intro φ hφ
  let ψ:Euclidean n→ℝ:=fun x=>φ x/a x
  have hs:tsupport ψ⊆tsupport φ:=by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (by simp [ψ,image_eq_zero_of_notMem_tsupport hn])
  have hψc:ContDiff ℝ 1 ψ:=by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx:x∈Ω
    · exact hφ.contDiff_one.contDiffAt.div (ha.contDiffAt (hΩ.mem_nhds hx)) (hpos x hx).ne'
    · have H:x∉tsupport φ:=fun hh=>hx (hφ.2.2 hh)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds H] with y hy
      simp [ψ,image_eq_zero_of_notMem_tsupport hy]
  have hψ:IsC1TestOn Ω ψ:=⟨hψc,hφ.2.1.of_isClosed_subset isClosed_closure hs,
    hs.trans hφ.2.2⟩
  have hTest:=scalar_weak_identity_C1 hΩ v F hvI hF hw0 ψ hψ
  let K:=tsupport φ
  have hK:IsCompact K:=hφ.2.1
  have hKU:K⊆Ω:=hφ.2.2
  let b(i:Fin n)(x:Euclidean n):=partialDeriv i a x*partialDeriv i u x/a x
  have hb(i:Fin n):ContinuousOn (b i) Ω:=
    ((actual_local_partial_continuous hΩ ha i).mul
      (actual_local_partial_continuous hΩ hu i)).div ha.continuousOn
        (fun x hx=>(hpos x hx).ne')
  have hD(i:Fin n):Integrable (fun x=>partialDeriv i u x*partialDeriv i φ x) volume:=
    compact_pair_integrable hK
      ((actual_local_partial_continuous hΩ hu i |>.mono hKU).integrableOn_compact hK)
      (hφ.continuous_partialDeriv i) (c1_partial_support i)
  have hB(i:Fin n):Integrable (fun x=>b i x*φ x) volume:=
    compact_pair_integrable hK ((hb i |>.mono hKU).integrableOn_compact hK) hφ.continuous Subset.rfl
  have hFψ:Integrable (fun x=>F x*ψ x) volume:=
    compact_pair_integrable hK (hF.integrableOn_compact_subset hKU hK) hψc.continuous hs
  have hcalc(i:Fin n):(∫x,v i x*partialDeriv i ψ x)=
      (∫x,partialDeriv i u x*partialDeriv i φ x)-(∫x,b i x*φ x):=by
    rw [←integral_sub (hD i) (hB i)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈Ω
    · have hE:(fun y=>a y*ψ y)=ᶠ[𝓝 x] φ:=by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        dsimp [ψ]
        field_simp [(hpos y hy).ne']
      have H:partialDeriv i (fun y=>a y*ψ y) x=partialDeriv i φ x:=by
        unfold partialDeriv
        rw [hE.fderiv_eq]
      rw [partialDeriv_mul ((ha.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
        (hψc.differentiable one_ne_zero x)] at H
      dsimp [v,b]
      have HA:a x*partialDeriv i ψ x=partialDeriv i φ x-partialDeriv i a x*ψ x:=by linarith
      calc
        _=partialDeriv i u x*(a x*partialDeriv i ψ x):=by ring
        _=partialDeriv i u x*(partialDeriv i φ x-partialDeriv i a x*ψ x):=by rw [HA]
        _=_:=by dsimp [ψ];ring
    · have h0:φ x=0:=hφ.eq_zero_of_notMem hx
      have h1:partialDeriv i φ x=0:=(hφ.partialDeriv_test i).eq_zero_of_notMem hx
      have h2:partialDeriv i ψ x=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hx (hφ.2.2 (hs (c1_partial_support i h))))
      rw [h0,h1,h2,mul_zero,mul_zero,mul_zero,sub_zero]
  simp_rw [hcalc,Finset.sum_sub_distrib] at hTest
  obtain ⟨χ,hχ,hχc,hχs,hχone⟩:=exists_compact_neighborhood_cutoff hK hΩ hKU
  let U:Euclidean n→ℝ:=fun x=>χ x*u x
  have hUc:ContDiff ℝ 1 U:=by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx:x∈Ω
    · have hχ1:ContDiff ℝ 1 χ:=hχ.of_le (by simp)
      exact hχ1.contDiffAt.mul (hu.contDiffAt (hΩ.mem_nhds hx))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h=>hx (hχs h))] with y hy
      simp [U,image_eq_zero_of_notMem_tsupport hy]
  have hUeq(x:Euclidean n)(hx:x∈K):U=ᶠ[𝓝 x] u:=by
    filter_upwards [hχone x hx] with y hy
    simp [U,hy]
  have hGreen:=euclideanWeakSchauder_integral_green_first hUc (hφ.1.of_le (by simp)) hφ.2.1
  have E0:(∫x,U x*Laplacian.laplacian φ x)=∫x,u x*Laplacian.laplacian φ x:=by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈K
    · rw [(hUeq x hx).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (euclideanWeakSchauder_laplacian_tsupport_subset φ h)),
        mul_zero,mul_zero]
  have E1(i:Fin n):(∫x,partialDeriv i U x*partialDeriv i φ x)=
      ∫x,partialDeriv i u x*partialDeriv i φ x:=by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈K
    · unfold partialDeriv
      rw [(hUeq x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (c1_partial_support i h)),mul_zero,mul_zero]
  rw [E0] at hGreen
  simp_rw [E1] at hGreen
  have E2:(fun x=>(-F x/a x-∑i:Fin n,b i x)*φ x)=
      fun x=>-(F x*ψ x)-∑i:Fin n,b i x*φ x:=by
    funext x
    rw [←Finset.sum_mul]
    dsimp [ψ]
    ring
  change (∫x,u x*Laplacian.laplacian φ x)=∫x,(-F x/a x-∑i:Fin n,b i x)*φ x
  rw [E2]
  have hneg:Integrable (fun x=>-(F x*ψ x)) volume:=hFψ.neg
  rw [integral_sub hneg (integrable_finsetSum _ (fun i _=>hB i))]
  have E3:(∫x,-(F x*ψ x))=-(∫x,F x*ψ x):=integral_neg _
  rw [E3,integral_finsetSum _ (fun i _=>hB i)]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
