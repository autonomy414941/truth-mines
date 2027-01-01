/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeSingularKernelHolder
import Mathlib.Tactic

/-! # Fixed-radius quantitative weak Poisson estimate

The Newton potential and its gradient have uniform bounds from actual
L¹ and Lp source moments. The weak harmonic difference is reproduced by
a fixed normalized radial smooth kernel on an intermediate ball. Its
value, gradient and second derivative are bounded using its actual L¹
norm and bounded compactly supported kernel derivatives. This gives a
uniform C¹,α representative estimate on the smaller ball, with constants
before all centers and fields. The larger radius margin permits genuine
interior reproduction. The proof follows the same Newton potential and
harmonic mean method as Viaclovsky, MIT 18.156, Lectures 3 and 8.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

/-- True near-zero and exterior size estimate, using the exact local
radial Lq moment and the L¹ norm outside unit radius. -/
private theorem kernel_convolution_size {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (hn:0<n){p q b A:ℝ}(hpq:p.HolderConjugate q)(hb:b≤0)(hβ:0<(n:ℝ)+b*q)
    (hA:0≤A){f:Euclidean n→ℝ}(hf:MemLp f (ENNReal.ofReal p) volume)(hfI:Integrable f)
    {K:Euclidean n→F}(hSize:∀z≠0,‖K z‖≤A*‖z‖^b)
    (x:Euclidean n)(hI:Integrable (fun y=>f y • K (x-y))):
    ‖euclideanConvolution f K x‖≤
      A*((euclideanSurfaceMass n/((n:ℝ)+b*q))^(1/q)*(∫y,|f y| ^p)^(1/p)+∫y,|f y|):=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  let W:=fun y:Euclidean n=>radialPower (Ioo 0 1) b (x-y)
  have hRP:=radialPower_inner (n:=n) hn zero_lt_one hβ
  obtain ⟨hW,hWI⟩:=radialPower_translated_Lq measurableSet_Ioo hpq.symm.pos hRP.1 x
  have hWi:=kernelPair_integrable hpq hf hW
  have hW0(y:Euclidean n):0≤W y:=radialPower_nonneg _ _ _
  have hWh:=kernelPair_holder hpq hf hW hW0
  have hP:(∫y,‖W y‖^q)^(1/q)=(euclideanSurfaceMass n/((n:ℝ)+b*q))^(1/q):=by
    change (∫y,‖radialPower (Ioo 0 1) b (x-y)‖^q)^(1/q)=_
    rw [hWI,hRP.2,Real.one_rpow,show euclideanSurfaceMass n*(1/((n:ℝ)+b*q))=
      euclideanSurfaceMass n/((n:ℝ)+b*q) by ring]
  change (∫y,|f y| * W y)≤(∫y,|f y| ^p)^(1/p)*(∫y,‖W y‖^q)^(1/q) at hWh
  rw [hP] at hWh
  have hDom:∀ᵐ y∂volume,‖f y • K (x-y)‖≤A*(|f y| * W y)+A*|f y|:=by
    filter_upwards [(volume:Measure (Euclidean n)).ae_ne x] with y hy
    have hz:x-y≠0:=sub_ne_zero.mpr hy.symm
    rw [norm_smul,Real.norm_eq_abs]
    by_cases H:‖x-y‖<1
    · have E:W y=‖x-y‖^b:=indicator_of_mem
          (show ‖x-y‖∈Ioo 0 1 from ⟨norm_pos_iff.mpr hz,H⟩) _
      rw [E]
      have H1:=mul_le_mul_of_nonneg_left (hSize _ hz) (abs_nonneg (f y))
      linarith only [H1,mul_nonneg hA (abs_nonneg (f y))]
    · have H1:‖x-y‖^b≤1:=by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_not_gt H) hb
      have H2:‖K (x-y)‖≤A:=(hSize _ hz).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left H1 hA)
      have H3:=mul_le_mul_of_nonneg_left H2 (abs_nonneg (f y))
      linarith only [H3,mul_nonneg hA (mul_nonneg (abs_nonneg (f y)) (hW0 y))]
  have h1:Integrable (fun y=>A*(|f y| * W y)):=hWi.const_mul A
  have h2:Integrable (fun y=>A*|f y|):=hfI.abs.const_mul A
  have hDomI:=integral_mono_ae hI.norm (h1.add h2) hDom
  change (∫y,‖f y • K (x-y)‖)≤∫y,A*(|f y| * W y)+A*|f y| at hDomI
  have hSum:=integral_add h1 h2
  change (∫y,A*(|f y| * W y)+A*|f y|)=(∫y,A*(|f y| * W y))+(∫y,A*|f y|) at hSum
  rw [hSum,integral_const_mul,integral_const_mul] at hDomI
  unfold euclideanConvolution
  calc
    _≤∫y,‖f y • K (x-y)‖:=norm_integral_le_integral_norm _
    _≤A*(∫y,|f y| * W y)+A*(∫y,|f y|):=hDomI
    _≤A*((∫y,|f y| ^p)^(1/p)*(euclideanSurfaceMass n/((n:ℝ)+b*q))^(1/q))+A*(∫y,|f y|):=
      add_le_add (mul_le_mul_of_nonneg_left hWh hA) le_rfl
    _=_:=by ring

private theorem compact_kernel_uniform_bound {F:Type*}[NormedAddCommGroup F]
    {k:Euclidean n→F}(hk:Continuous k)(hc:HasCompactSupport k):
    ∃C≥0,∀x,‖k x‖≤C:=by
  have hnorm:Continuous (fun x=>‖k x‖):=(@continuous_norm F inferInstance).comp hk
  obtain ⟨C,hC⟩:=hc.isCompact.exists_bound_of_continuousOn hnorm.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx:x∈tsupport k
  · have H:=hC x hx
    rw [Real.norm_of_nonneg (norm_nonneg (k x))] at H
    exact H.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _

private theorem bounded_kernel_convolution {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    {k:Euclidean n→F}(hk:Continuous k)(hc:HasCompactSupport k)
    {K:ℝ}(hbd:∀x,‖k x‖≤K)
    {f:Euclidean n→ℝ}(hf:Integrable f)(x:Euclidean n):
    ‖euclideanConvolution f k x‖≤K*(∫y,|f y|):=by
  have hI:=euclideanConvolution_integrable hf.locallyIntegrable hk hc x
  unfold euclideanConvolution
  calc
    _≤∫y,‖f y • k (x-y)‖:=norm_integral_le_integral_norm _
    _≤∫y,K*|f y|:=by
      apply integral_mono hI.norm (hf.abs.const_mul K)
      intro y
      change ‖f y • k (x-y)‖≤K*|f y|
      rw [norm_smul,Real.norm_eq_abs,mul_comm K]
      exact mul_le_mul_of_nonneg_left (hbd _) (abs_nonneg _)
    _=_:=integral_const_mul _ _

private theorem zero_extension_abs_integral {U:Set (Euclidean n)}(hU:MeasurableSet U)(f:Euclidean n→ℝ):
    (∫x,|U.indicator f x|)=∫x in U,|f x|:=by
  rw [←integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈U <;> simp [hx]

private theorem zero_extension_power_integral {U:Set (Euclidean n)}(hU:MeasurableSet U)
    (f:Euclidean n→ℝ){p:ℝ}(hp:0<p):
    (∫x,|U.indicator f x| ^p)=∫x in U,|f x| ^p:=by
  rw [←integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈U <;> simp [hx,Real.zero_rpow hp.ne']

private theorem euclidean_ball_volume_center (c:Euclidean n)(r:ℝ):
    volume.real (ball c r)=volume.real (ball (0:Euclidean n) r):=by
  have hpre:(fun z:Euclidean n=>z+c) ⁻¹' ball c r=ball 0 r:=by
    ext z
    simp [mem_ball,dist_eq_norm]
  unfold Measure.real
  rw [←(measurePreserving_add_right (volume:Measure (Euclidean n)) c).measure_preimage
    measurableSet_ball.nullMeasurableSet,hpre]

/-- Uniform fixed-radius quantitative local weak Poisson regularity for
n≥3,p>n. The constant is chosen before centers and fields. Actual L¹
value and source moments and Lp source norm on B(c,8R), together with
the true weak equation, give an almost-everywhere C¹ representative
on B(c,R), uniform value/Fréchet gradient bounds on its closure, and
the full native Hölder gradient exponent 1−n/p. -/
theorem weak_poisson_local_C1_holder_uniform (hn:3≤n){p q R M P J:ℝ}
    (hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)(hR:0<R)
    (hM:0≤M)(hP:0≤P)(hJ:0≤J):
    ∃C:ℝ≥0,∀(c:Euclidean n)(u f:Euclidean n→ℝ),
      IntegrableOn u (ball c (8*R))→IntegrableOn f (ball c (8*R))→
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball c (8*R)))→
      (∫x in ball c (8*R),|u x|)≤M→
      (∫x in ball c (8*R),|f x| ^p)^(1/p)≤P→
      (∫x in ball c (8*R),|f x|)≤J→
      (∀φ,IsSmoothTestOn (ball c (8*R)) φ→(∫x,u x*Δ φ x)=∫x,f x*φ x)→
      ∃v:Euclidean n→ℝ,ContDiff ℝ 1 v∧u=ᵐ[volume.restrict (ball c R)]v∧
        (∀x∈closedBall c R,‖v x‖≤(C:ℝ)∧‖fderiv ℝ v x‖≤(C:ℝ))∧
        HolderOnWith C (Real.toNNReal (1-(n:ℝ)/p)) (fderiv ℝ v) (closedBall c R):=by
  have hn0:0<n:=by omega
  have hn3:(3:ℝ)≤n:=by exact_mod_cast hn
  let α:=1-(n:ℝ)/p
  have hα:0<α:=sub_pos.mpr ((div_lt_one hpq.pos).mpr hp)
  have hα1:α≤1:=by dsimp [α];linarith [div_nonneg (Nat.cast_nonneg n) hpq.pos.le]
  let b0:ℝ:=2-(n:ℝ)
  let b1:ℝ:=1-(n:ℝ)
  have hb0:b0≤0:=by dsimp [b0];linarith
  have hb1:b1≤0:=by dsimp [b1];linarith
  have he0:0<(n:ℝ)+b0*q:=by
    have H:=(newton_exponents hn0 hp hpq).2.2.1
    change 0<(n:ℝ)+b1*q at H
    dsimp [b0,b1] at *
    nlinarith [hpq.symm.pos]
  have he1:0<(n:ℝ)+b1*q:=(newton_exponents hn0 hp hpq).2.2.1
  let A0:=valueConstant n
  let A1:ℝ:=(euclideanSurfaceMass n)⁻¹
  have hA0:0≤A0:=abs_nonneg _
  have hA1:0≤A1:=inv_nonneg.mpr (euclideanSurfaceMass_pos hn0).le
  let B0:ℝ:=(euclideanSurfaceMass n/((n:ℝ)+b0*q))^(1/q)
  let B1:ℝ:=(euclideanSurfaceMass n/((n:ℝ)+b1*q))^(1/q)
  have hB0:0≤B0:=by positivity [euclideanSurfaceMass_pos hn0]
  have hB1:0≤B1:=by positivity [euclideanSurfaceMass_pos hn0]
  let N0:=A0*(B0*P+J)
  let N1:=A1*(B1*P+J)
  have hN0:0≤N0:=by positivity
  have hN1:0≤N1:=by positivity
  let κ:=euclideanRadialKernel (n:=n) (R/2)
  have hk:ContDiff ℝ ∞ κ:=euclideanRadialKernel_smooth _
  have hkC:HasCompactSupport κ:=euclideanRadialKernel_compact (half_pos hR)
  have hk1:ContDiff ℝ ∞ (fderiv ℝ κ):=hk.fderiv_right (by simp)
  have hk2:ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ κ)):=hk1.fderiv_right (by simp)
  obtain ⟨K0,hK0,hκ0⟩:=compact_kernel_uniform_bound hk.continuous hkC
  obtain ⟨K1,hK1,hκ1⟩:=compact_kernel_uniform_bound hk1.continuous (hkC.fderiv ℝ)
  obtain ⟨K2,hK2,hκ2⟩:=compact_kernel_uniform_bound hk2.continuous ((hkC.fderiv ℝ).fderiv ℝ)
  obtain ⟨CG,hCG,hGrad⟩:=gamma_convolution_fderiv_holder hn hp hpq
  let W:=M+volume.real (ball (0:Euclidean n) (2*R))*N0
  have hW:0≤W:=by positivity
  let C0:=N0+K0*W
  let C1:=N1+K1*W
  let C2:=K2*W*(2*R)^(1-α)+CG*P
  have hC0:0≤C0:=by positivity
  have hC1:0≤C1:=by positivity
  have hC2:0≤C2:=by positivity
  let C:ℝ≥0:=⟨C0+C1+C2,by positivity⟩
  have hCeq:(C:ℝ)=C0+C1+C2:=rfl
  have hC0':C0≤(C:ℝ):=by rw [hCeq];linarith
  have hC1':C1≤(C:ℝ):=by rw [hCeq];linarith
  have hC2':C2≤(C:ℝ):=by rw [hCeq];linarith
  refine ⟨C,?_⟩
  intro c u f hu hfI hf hU0 hF0 hF1 hweak
  let U:=ball c (8*R)
  let V:=ball c (2*R)
  have hVU:V⊆U:=ball_subset_ball (by linarith)
  let f0:=U.indicator f
  have hf0I:Integrable f0:=(integrable_indicator_iff measurableSet_ball).mpr hfI
  have hf0:MemLp f0 (ENNReal.ofReal p) volume:=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
  have hF0':(∫x,|f0 x| ^p)^(1/p)≤P:=by
    rw [zero_extension_power_integral measurableSet_ball f hpq.pos];exact hF0
  have hF1':(∫x,|f0 x|)≤J:=by rw [zero_extension_abs_integral measurableSet_ball];exact hF1
  let N:=euclideanConvolution f0 (gamma n)
  have hN:=gamma_convolution_C1 hn hp hpq hf0 hf0I
  have hNC:ContDiff ℝ 1 N:=hN.2.2.1
  have hND:fderiv ℝ N=euclideanConvolution f0 (fderiv ℝ (gamma n)):=hN.2.2.2
  have hNbd0 (x:Euclidean n):‖N x‖≤N0:=by
    have H:=kernel_convolution_size hn0 hpq hb0 he0 hA0 hf0 hf0I
      (K:=gamma n) (fun z _=>by rw [Real.norm_eq_abs,gamma_abs]) x (hN.1 x)
    change ‖N x‖≤A0*(B0*(∫y,|f0 y| ^p)^(1/p)+∫y,|f0 y|) at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hF0' hB0) hF1') hA0)
  have hNbd1 (x:Euclidean n):‖fderiv ℝ N x‖≤N1:=by
    rw [hND]
    have H:=kernel_convolution_size hn0 hpq hb1 he1 hA1 hf0 hf0I
      (K:=fderiv ℝ (gamma n)) (fun z hz=>by
        simpa only [A1,b1,div_eq_mul_inv,mul_comm] using (gamma_fderiv_norm hn hz).le) x (hN.2.1 x)
    change _≤A1*(B1*(∫y,|f0 y| ^p)^(1/p)+∫y,|f0 y|) at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hF0' hB1) hF1') hA1)
  have hNI:IntegrableOn N U:=
    (hNC.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c (8*R))).mono_set ball_subset_closedBall
  let w:=fun x=>u x-N x
  have hwI:IntegrableOn w U:=hu.sub hNI
  have hwh:∀φ,IsSmoothTestOn U φ→(∫x,w x*Δ φ x)=0:=by
    intro φ hφ
    have hInt:=local_test_mul_integrable measurableSet_ball hu (euclidean_laplacian_test hφ)
    have hNw:=gamma_convolution_weak hn hf0I φ hφ.1 hφ.2.1
    change Integrable (fun x=>N x*Δ φ x)∧(∫x,N x*Δ φ x)=∫x,f0 x*φ x at hNw
    simp only [w,sub_mul]
    rw [integral_sub hInt hNw.1,hweak φ hφ,hNw.2,localized_test_integral hφ,sub_self]
  have h8:4*(2*R)=8*R:=by ring
  have hwI':IntegrableOn w (ball c (4*(2*R))):=by rw [h8];exact hwI
  have hwh':∀φ,IsSmoothTestOn (ball c (4*(2*R))) φ→(∫x,w x*Δ φ x)=0:=by
    rw [h8];exact hwh
  obtain ⟨h0,hh0,hAE,hLap⟩:=weak_harmonic_local_smooth_representative hn0
    (show 0<2*R by positivity) c w hwI' hwh'
  let w0:=V.indicator w
  have hwV:IntegrableOn w V:=hwI.mono_set hVU
  have hw0I:Integrable w0:=(integrable_indicator_iff measurableSet_ball).mpr hwV
  have huV:IntegrableOn u V:=hu.mono_set hVU
  have hconst:IntegrableOn (fun _:Euclidean n=>N0) V:=integrableOn_const measure_ball_lt_top.ne
  have hW0:(∫y,|w0 y|)≤W:=by
    rw [zero_extension_abs_integral measurableSet_ball]
    have H: (∫y in V,|w y|)≤∫y in V,|u y|+N0:=
      setIntegral_mono_on hwV.abs (huV.abs.add hconst) measurableSet_ball (fun z _=>
        (abs_sub (u z) (N z)).trans (add_le_add le_rfl (by simpa only [Real.norm_eq_abs] using hNbd0 z)))
    rw [integral_add huV.abs hconst,integral_const,smul_eq_mul] at H
    have hM':(∫y in V,|u y|)≤M:=(setIntegral_mono_set hu.abs
      (Eventually.of_forall (fun _=>abs_nonneg _)) hVU.eventuallySubset).trans hU0
    have hvol:volume.real V=volume.real (ball (0:Euclidean n) (2*R)):=euclidean_ball_volume_center c _
    have hreal:(volume.restrict V).real univ=volume.real V:=by simp [Measure.real]
    rw [hreal,hvol] at H
    exact H.trans (add_le_add hM' le_rfl)
  let h:=euclideanConvolution w0 κ
  have hh:ContDiff ℝ ∞ h:=euclideanConvolution_smooth hw0I.locallyIntegrable hk hkC
  have hd1:fderiv ℝ h=euclideanConvolution w0 (fderiv ℝ κ):=
    euclideanConvolution_fderiv hw0I.locallyIntegrable hk hkC
  have hd2:fderiv ℝ (fderiv ℝ h)=euclideanConvolution w0 (fderiv ℝ (fderiv ℝ κ)):=by
    rw [hd1,euclideanConvolution_fderiv hw0I.locallyIntegrable hk1 (hkC.fderiv ℝ)]
  have hh0bd(x:Euclidean n):‖h x‖≤K0*W:=
    (bounded_kernel_convolution hk.continuous hkC hκ0 hw0I x).trans
      (mul_le_mul_of_nonneg_left hW0 hK0)
  have hh1bd(x:Euclidean n):‖fderiv ℝ h x‖≤K1*W:=by
    rw [hd1]
    exact (bounded_kernel_convolution hk1.continuous (hkC.fderiv ℝ) hκ1 hw0I x).trans
      (mul_le_mul_of_nonneg_left hW0 hK1)
  have hh2bd(x:Euclidean n):‖fderiv ℝ (fderiv ℝ h) x‖≤K2*W:=by
    rw [hd2]
    exact (bounded_kernel_convolution hk2.continuous ((hkC.fderiv ℝ).fderiv ℝ) hκ2 hw0I x).trans
      (mul_le_mul_of_nonneg_left hW0 hK2)
  have hAElocal:∀ᵐ y∂volume,y∈V→w y=h0 y:=
    (ae_restrict_iff' measurableSet_ball).mp hAE
  have hMean(x:Euclidean n)(hx:x∈ball c (3*R/2)):h x=h0 x:=by
    have hsub:closedBall x (R/2)⊆V:=by
      intro y hy
      have D:=dist_triangle y x c
      change dist y c<2*R
      linarith [mem_closedBall.mp hy,mem_ball.mp hx]
    calc
      h x=euclideanConvolution h0 κ x:=by
        unfold h euclideanConvolution
        apply integral_congr_ae
        filter_upwards [hAElocal] with y hy
        by_cases hyV:y∈V
        · rw [show w0 y=w y from indicator_of_mem hyV _,hy hyV]
        · have H:x-y∉tsupport κ:=by
            intro hz
            have H0:=euclideanRadialKernel_support (n:=n) (half_pos hR) hz
            apply hyV
            apply hsub
            rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
            exact (mem_closedBall_zero_iff.mp H0)
          rw [image_eq_zero_of_notMem_tsupport H,smul_zero,smul_zero]
      _=h0 x:=by
        rw [euclideanConvolution_scalar_swap]
        have H:=euclideanRadialKernel_harmonic_mean_at hn0 (half_pos hR) hh0 x
          (fun y hy=>hLap y (hsub (ball_subset_closedBall hy)))
        simpa only [euclideanConvolution,smul_eq_mul,mul_comm,κ] using H
  let v:=fun x=>h x+N x
  have hv:ContDiff ℝ 1 v:=(hh.of_le (by simp)).add hNC
  have hvAE:u=ᵐ[volume.restrict (ball c R)]v:=by
    have hs:ball c R⊆V:=ball_subset_ball (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hAE,ae_restrict_mem measurableSet_ball] with x hx hx'
    change u x-N x=h0 x at hx
    change u x=h x+N x
    rw [hMean x (ball_subset_ball (by linarith) hx')]
    linarith
  have hvD(z:Euclidean n):fderiv ℝ v z=fderiv ℝ h z+fderiv ℝ N z:=
    fderiv_fun_add (hh.differentiable (by simp) z) (hNC.differentiable one_ne_zero z)
  have hvBd(x:Euclidean n):‖v x‖≤(C:ℝ)∧‖fderiv ℝ v x‖≤(C:ℝ):=by
    constructor
    · exact ((norm_add_le _ _).trans (add_le_add (hh0bd x) (hNbd0 x))).trans
        (by dsimp [C0] at hC0';linarith)
    · rw [hvD]
      exact ((norm_add_le _ _).trans (add_le_add (hh1bd x) (hNbd1 x))).trans
        (by dsimp [C1] at hC1';linarith)
  refine ⟨v,hv,hvAE,fun x _=>hvBd x,?_⟩
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ (Real.toNNReal α).coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  have Hh:‖fderiv ℝ h x-fderiv ℝ h y‖≤K2*W*‖x-y‖:=
    (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>(hh.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero z)
      (fun z _=>hh2bd z) hy hx
  have hEst:‖fderiv ℝ v x-fderiv ℝ v y‖≤(C:ℝ)*‖x-y‖^α:=by
    by_cases hxy:x=y
    · subst y
      rw [sub_self,norm_zero,sub_self,norm_zero]
      exact mul_nonneg C.coe_nonneg (Real.rpow_nonneg le_rfl _)
    have hδ:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hdist:‖x-y‖≤2*R:=by
      rw [←dist_eq_norm]
      have H:=dist_triangle x c y
      rw [dist_comm c y] at H
      linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
    have hpow:=Real.rpow_le_rpow hδ.le hdist (sub_nonneg.mpr hα1)
    have he:‖x-y‖=‖x-y‖^(1-α)*‖x-y‖^α:=by
      rw [←Real.rpow_add hδ,show 1-α+α=1 by ring,Real.rpow_one]
    have hHh:‖fderiv ℝ h x-fderiv ℝ h y‖≤K2*W*(2*R)^(1-α)*‖x-y‖^α:=by
      calc
        _≤K2*W*‖x-y‖:=Hh
        _=K2*W*‖x-y‖^(1-α)*‖x-y‖^α:=(congrArg (fun t=>K2*W*t) he).trans (by ring)
        _≤_:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (mul_nonneg hK2 hW)) (Real.rpow_nonneg hδ.le _)
    have hHN:‖fderiv ℝ N x-fderiv ℝ N y‖≤CG*P*‖x-y‖^α:=
      (hGrad f0 hf0 hf0I x y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hF0' hCG) (Real.rpow_nonneg hδ.le _))
    rw [hvD,hvD,show (fderiv ℝ h x+fderiv ℝ N x)-(fderiv ℝ h y+fderiv ℝ N y)=
      (fderiv ℝ h x-fderiv ℝ h y)+(fderiv ℝ N x-fderiv ℝ N y) by abel]
    calc
      _≤‖fderiv ℝ h x-fderiv ℝ h y‖+‖fderiv ℝ N x-fderiv ℝ N y‖:=norm_add_le _ _
      _≤K2*W*(2*R)^(1-α)*‖x-y‖^α+CG*P*‖x-y‖^α:=add_le_add hHh hHN
      _=C2*‖x-y‖^α:=by dsimp [C2];ring
      _≤_:=mul_le_mul_of_nonneg_right hC2' (Real.rpow_nonneg hδ.le _)
  have H:dist (fderiv ℝ v x) (fderiv ℝ v y)≤(C:ℝ)*(dist x y)^(Real.toNNReal α:ℝ):=by
    rw [Real.coe_toNNReal _ hα.le,dist_eq_norm,dist_eq_norm]
    exact hEst
  exact_mod_cast H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
