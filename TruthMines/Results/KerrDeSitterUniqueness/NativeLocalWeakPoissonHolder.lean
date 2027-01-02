/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingularKernelHolder
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! # Local weak Poisson regularity with the full Lp gradient exponent

For arbitrary finite dimension at least three, an integrable weak
distributional solution with genuine Lp source, p>n, has a C¹
representative with derivative Hölder of exact exponent 1-n/p on the
smaller ball. Localizing the actual source as a zero extension gives
the Newton potential. Its distributional identity, genuine derivative
and near/far estimates combine with the local Weyl lemma for the
difference. This follows the Newton-potential proof of Viaclovsky,
MIT 18.156, Lectures 3 and 8, without an a priori C² solution.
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

private theorem local_test_mul_integrable {U:Set (Euclidean n)}(hU:MeasurableSet U)
    {u φ:Euclidean n→ℝ}(hu:IntegrableOn u U)(hφ:IsSmoothTestOn U φ):
    Integrable (fun x=>u x*φ x):=by
  have hI:Integrable (U.indicator u):=(integrable_indicator_iff hU).mpr hu
  obtain ⟨M,hM⟩:=hφ.2.1.isCompact.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hb(x:Euclidean n):‖φ x‖≤max M 0:=by
    by_cases hx:x∈tsupport φ
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  apply (hI.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hb)).congr
  filter_upwards with x
  by_cases hx:x∈U
  · rw [indicator_of_mem hx]
  · rw [hφ.eq_zero_of_notMem hx,mul_zero,mul_zero]

private theorem localized_test_integral {U:Set (Euclidean n)}{f φ:Euclidean n→ℝ}
    (hφ:IsSmoothTestOn U φ):
    (∫x,U.indicator f x*φ x)=∫x,f x*φ x:=by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈U
  · rw [indicator_of_mem hx]
  · rw [hφ.eq_zero_of_notMem hx,mul_zero,mul_zero]

/-- The exact translated Newton potential has a full-order Hölder
gradient for p>n, with a constant independent of the scalar data. -/
theorem gamma_convolution_fderiv_holder (hn:3≤n){p q:ℝ}(hp:(n:ℝ)<p)
    (hpq:p.HolderConjugate q):
    ∃C≥0,∀f:Euclidean n→ℝ,MemLp f (ENNReal.ofReal p) volume→Integrable f→
      ∀x y:Euclidean n,
        ‖fderiv ℝ (euclideanConvolution f (gamma n)) x-
          fderiv ℝ (euclideanConvolution f (gamma n)) y‖≤
        C*(∫z,|f z| ^p)^(1/p)*‖x-y‖^(1-(n:ℝ)/p):=by
  let A:ℝ:=(euclideanSurfaceMass n)⁻¹
  let B:ℝ:=((n:ℝ)+1)/euclideanSurfaceMass n
  have hS:=euclideanSurfaceMass_pos (n:=n) (by omega:0<n)
  have hA:0≤A:=inv_nonneg.mpr hS.le
  have hB:0≤B:=by positivity
  have hK:Measurable (fderiv ℝ (gamma n)):=measurable_fderiv ℝ (gamma n)
  have hSize(z:Euclidean n)(hz:z≠0):
      ‖fderiv ℝ (gamma n) z‖≤A*‖z‖^(1-(n:ℝ)):=by
    simpa only [A,div_eq_mul_inv,mul_comm] using (gamma_fderiv_norm hn hz).le
  have hDiff(z:Euclidean n)(hz:z≠0):DifferentiableAt ℝ (fderiv ℝ (gamma n)) z:=
    ((gamma_smoothAt hz).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have hDer(z:Euclidean n)(hz:z≠0):
      ‖fderiv ℝ (fderiv ℝ (gamma n)) z‖≤B*‖z‖^(-(n:ℝ)):=by
    simpa only [B,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using gamma_hessian_norm_le hn hz
  obtain ⟨C,hC,hHolder⟩:=singularKernel_convolution_holder (by omega:0<n) hp hpq
    hK hA hB hSize hDiff hDer
  refine ⟨C,hC,?_⟩
  intro f hf hfI x y
  have hD: fderiv ℝ (euclideanConvolution f (gamma n))=
      euclideanConvolution f (fderiv ℝ (gamma n)):=(gamma_convolution_C1 hn hp hpq hf hfI).2.2.2
  rw [hD]
  exact (hHolder f hf hfI).2 x y

private theorem smooth_gradient_holder {v:Euclidean n→ℝ}(hv:ContDiff ℝ ∞ v)
    {α R:ℝ}(hα1:α≤1)(hR:0<R)(c:Euclidean n):
    ∃D≥0,∀x∈closedBall c R,∀y∈closedBall c R,
      ‖fderiv ℝ v x-fderiv ℝ v y‖≤D*‖x-y‖^α:=by
  have hvD:ContDiff ℝ ∞ (fderiv ℝ v):=hv.fderiv_right (by simp)
  have hcont:Continuous (fderiv ℝ (fderiv ℝ v)):=hvD.continuous_fderiv (by simp)
  have hOp:Continuous (fun L:Euclidean n→L[ℝ]Euclidean n→L[ℝ]ℝ=>‖L‖):=
    @continuous_norm (Euclidean n→L[ℝ]Euclidean n→L[ℝ]ℝ) inferInstance
  have hNorm:Continuous (fun z:Euclidean n=>‖fderiv ℝ (fderiv ℝ v) z‖):=
    hOp.comp hcont
  obtain ⟨M,hM⟩:=(isCompact_closedBall c R).exists_bound_of_continuousOn hNorm.continuousOn
  have hM' (z:Euclidean n)(hz:z∈closedBall c R):‖fderiv ℝ (fderiv ℝ v) z‖≤M:=by
    simpa only [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ v) z))] using hM z hz
  let M0:=max M 0
  have hM0:0≤M0:=le_max_right _ _
  let D:=M0*(2*R)^(1-α)
  have hD:0≤D:=by positivity
  refine ⟨D,hD,?_⟩
  intro x hx y hy
  by_cases hxy:x=y
  · subst y
    rw [sub_self,norm_zero,sub_self,norm_zero]
    exact mul_nonneg hD (Real.rpow_nonneg le_rfl _)
  have hδ:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hLip:‖fderiv ℝ v x-fderiv ℝ v y‖≤M0*‖x-y‖:=
    (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>hvD.differentiable (by simp) z)
      (fun z hz=>(hM' z hz).trans (le_max_left _ _)) hy hx
  have hdist:‖x-y‖≤2*R:=by
    rw [←dist_eq_norm]
    have H:=dist_triangle x c y
    rw [dist_comm c y] at H
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  have hpow:‖x-y‖^(1-α)≤(2*R)^(1-α):=
    Real.rpow_le_rpow hδ.le hdist (sub_nonneg.mpr hα1)
  have he:‖x-y‖=‖x-y‖^(1-α)*‖x-y‖^α:=by
    rw [←Real.rpow_add hδ,show 1-α+α=1 by ring,Real.rpow_one]
  calc
    _≤M0*‖x-y‖:=hLip
    _=M0*‖x-y‖^(1-α)*‖x-y‖^α:=(congrArg (fun t=>M0*t) he).trans (by ring)
    _≤D*‖x-y‖^α:=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM0) (Real.rpow_nonneg hδ.le _)

/-- Local weak Poisson C¹,α regularity, n≥3, p>n and α=1−n/p.
The input is the actual distributional identity for compact smooth tests
in the four-radius ball, and ordinary local L¹ and Lp hypotheses. No
smoothness or continuity of the original representative is assumed.
The output is a genuine C¹ representative, a.e. equal to the given
solution on the interior ball, with literal Hölder Fréchet derivative
on the closed interior ball. -/
theorem weak_poisson_local_C1_holder_representative (hn:3≤n){p q R:ℝ}
    (hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)(hR:0<R)(c:Euclidean n)
    (u f:Euclidean n→ℝ)(hu:IntegrableOn u (ball c (4*R)))
    (hfI:IntegrableOn f (ball c (4*R)))
    (hf:MemLp f (ENNReal.ofReal p) (volume.restrict (ball c (4*R))))
    (hweak:∀φ,IsSmoothTestOn (ball c (4*R)) φ→
      (∫x,u x*Δ φ x)=∫x,f x*φ x):
    ∃v:Euclidean n→ℝ,ContDiff ℝ 1 v∧u=ᵐ[volume.restrict (ball c R)]v∧
      ∃C:ℝ≥0,HolderOnWith C (Real.toNNReal (1-(n:ℝ)/p)) (fderiv ℝ v) (closedBall c R):=by
  let U:=ball c (4*R)
  let f0:=U.indicator f
  have hf0I:Integrable f0:=(integrable_indicator_iff measurableSet_ball).mpr hfI
  have hf0:MemLp f0 (ENNReal.ofReal p) volume:=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
  let N:=euclideanConvolution f0 (gamma n)
  have hNC:ContDiff ℝ 1 N:=(gamma_convolution_C1 hn hp hpq hf0 hf0I).2.2.1
  have hNI:IntegrableOn N U:=
    (hNC.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c (4*R))).mono_set ball_subset_closedBall
  let w:=fun x=>u x-N x
  have hwI:IntegrableOn w U:=hu.sub hNI
  have hwh:∀φ,IsSmoothTestOn U φ→(∫x,w x*Δ φ x)=0:=by
    intro φ hφ
    have hφL:=euclidean_laplacian_test hφ
    have hInt:=local_test_mul_integrable measurableSet_ball hu hφL
    have hNw:=gamma_convolution_weak hn hf0I φ hφ.1 hφ.2.1
    change Integrable (fun x=>N x*Δ φ x)∧(∫x,N x*Δ φ x)=∫x,f0 x*φ x at hNw
    simp only [w,sub_mul]
    rw [integral_sub hInt hNw.1,hweak φ hφ,hNw.2,localized_test_integral hφ,sub_self]
  obtain ⟨v0,hv0,hae,_⟩:=weak_harmonic_local_smooth_representative
    (by omega:0<n) hR c w hwI hwh
  let v:=fun x=>v0 x+N x
  have hv:ContDiff ℝ 1 v:=(hv0.of_le (by simp)).add hNC
  have hvAE:u=ᵐ[volume.restrict (ball c R)]v:=by
    filter_upwards [hae] with x hx
    change u x-N x=v0 x at hx
    change u x=v0 x+N x
    linarith
  let α:=1-(n:ℝ)/p
  have hα:0<α:=sub_pos.mpr ((div_lt_one hpq.pos).mpr hp)
  have hα1:α≤1:=by
    dsimp [α]
    linarith [div_nonneg (Nat.cast_nonneg n) hpq.pos.le]
  obtain ⟨C,hC,hNHolder⟩:=gamma_convolution_fderiv_holder hn hp hpq
  let P:ℝ:=(∫z,|f0 z| ^p)^(1/p)
  have hP:0≤P:=Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) _
  obtain ⟨D,hD,hv0Holder⟩:=smooth_gradient_holder hv0 hα1 hR c
  let K:ℝ≥0:=⟨D+C*P,add_nonneg hD (mul_nonneg hC hP)⟩
  refine ⟨v,hv,hvAE,K,?_⟩
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ (Real.toNNReal α).coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  have hfderiv(z:Euclidean n):fderiv ℝ v z=fderiv ℝ v0 z+fderiv ℝ N z:=
    fderiv_fun_add (hv0.differentiable (by simp) z) (hNC.differentiable one_ne_zero z)
  have hEst:‖fderiv ℝ v x-fderiv ℝ v y‖≤(K:ℝ)*‖x-y‖^α:=by
    rw [hfderiv,hfderiv,show (fderiv ℝ v0 x+fderiv ℝ N x)-
      (fderiv ℝ v0 y+fderiv ℝ N y)=
      (fderiv ℝ v0 x-fderiv ℝ v0 y)+(fderiv ℝ N x-fderiv ℝ N y) by abel]
    calc
      _≤‖fderiv ℝ v0 x-fderiv ℝ v0 y‖+‖fderiv ℝ N x-fderiv ℝ N y‖:=norm_add_le _ _
      _≤D*‖x-y‖^α+C*P*‖x-y‖^α:=
        add_le_add (hv0Holder x hx y hy) (hNHolder f0 hf0 hf0I x y)
      _=_:=by rw [show (K:ℝ)=D+C*P from rfl];ring
  have H:dist (fderiv ℝ v x) (fderiv ℝ v y)≤(K:ℝ)*(dist x y)^(Real.toNNReal α:ℝ):=by
    rw [Real.coe_toNNReal _ hα.le,dist_eq_norm,dist_eq_norm]
    exact hEst
  exact_mod_cast H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
