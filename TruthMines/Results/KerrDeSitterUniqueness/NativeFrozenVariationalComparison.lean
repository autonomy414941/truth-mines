/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.DivergenceOperator
public import TruthMines.Core.Analysis.CompactTests
import Mathlib.Tactic

/-! # Scalar frozen-coefficient variational comparison

The genuine gradient forcing is a continuous linear functional
on the native Sobolev Hilbert space. Smooth-test identities extend
through the actual H¹₀ closure, and a constant flux contributes
zero. The correction solves the frozen positive scalar operator
using the existing native Lax--Milgram theorem. Subtraction gives
the actual weak harmonic comparison and its sharp energy estimate.

This is the scalar variational comparison in Ambrosio, Lecture Notes
on Partial Differential Equations (2009--2010), §10, (10.2)--(10.5).
It does not assert harmonic decay or a Schauder estimate. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp

namespace TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison

variable {n:ℕ}
abbrev E (n:ℕ):=EuclideanSpace ℝ (Fin n)

/-- The actual vector divergence forcing as a continuous linear
functional of the native weak gradient components. -/
def gradientRHSCLM {U:Set (E n)} (F:Fin n→E n→ℝ)
    (hF:∀i,MemLp (F i) 2 (volume.restrict U)):AmbientH1 U→L[ℝ]ℝ:=
  (innerSL ℝ (WithLp.toLp 2 (fun i=> (hF i).toLp (F i)))).comp
    (WithLp.sndL 2 ℝ (Lp ℝ 2 (volume.restrict U)) (WithLp 2 (Fin n→Lp ℝ 2 (volume.restrict U))))

theorem gradientRHSCLM_apply {U:Set (E n)} (F:Fin n→E n→ℝ)
    (hF:∀i,MemLp (F i) 2 (volume.restrict U))(v:AmbientH1 U):
    gradientRHSCLM F hF v=∫x in U,∑i:Fin n,F i x*ambientGrad v i x:=by
  change inner ℝ (WithLp.toLp 2 (fun i=> (hF i).toLp (F i))) (WithLp.snd v)=_
  have hi(i:Fin n):Integrable (fun x=>F i x*ambientGrad v i x) (volume.restrict U):=
    (hF i).integrable_mul (Lp.memLp (ambientGrad v i))
  rw [PiLp.inner_apply,integral_finsetSum _ (fun i _=>hi i)]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ ((hF i).toLp (F i)) (ambientGrad v i)=_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hF i).coeFn_toLp] with x hx
  simp [RCLike.inner_apply,hx,mul_comm]

private theorem gradientRHSCLM_test {U:Set (E n)} (F:Fin n→E n→ℝ)
    (hF:∀i,MemLp (F i) 2 (volume.restrict U)){φ:E n→ℝ}(hφ:IsSmoothTestOn U φ):
    gradientRHSCLM F hF (testToH1 U hφ).1=∫x in U,∑i:Fin n,F i x*partialDeriv i φ x:=by
  rw [gradientRHSCLM_apply]
  apply integral_congr_ae
  have h:∀ᵐ x∂volume.restrict U,∀i:Fin n,
      ambientGrad (testToH1 U hφ).1 i x=partialDeriv i φ x:=
    ae_all_iff.mpr fun i=>(hφ.memLp_partialDeriv_restrict i 2).coeFn_toLp
  filter_upwards [h] with x hx
  simp [hx]

private theorem ambientCLM_zero_on_H1Zero {U:Set (E n)}
    (D:AmbientH1 U→L[ℝ]ℝ)
    (h:∀φ:E n→ℝ,∀hφ:IsSmoothTestOn U φ,D (testToH1 U hφ).1=0)
    (v:H1ZeroSpace U):D v.1=0:=by
  have hclosed:IsClosed (D.ker:Set (AmbientH1 U)):=isClosed_eq D.continuous continuous_const
  have hs:(Submodule.span ℝ
      {x:AmbientH1 U|∃ φ,∃ hφ:IsSmoothTestOn U φ,x=(testToH1 U hφ).1})≤D.ker:=by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ,hφ,rfl⟩
    exact h φ hφ
  have hsub:H1ZeroSubmodule U≤D.ker:=Submodule.topologicalClosure_minimal _ hs hclosed
  exact hsub v.2

/-- Extend an actual compact smooth-test divergence-forcing
identity to every native H¹₀ test. -/
theorem weak_gradient_rhs_to_H1Zero {U:Set (E n)}(hU:MeasurableSet U)
    {L:DivergenceEllipticOp n}{Λ B₀ C₀:ℝ}(hbd:L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {u:E n→ℝ}{Du:Fin n→E n→ℝ}(hu:HasH1GradOn U u Du)
    (F:Fin n→E n→ℝ)(hF:∀i,MemLp (F i) 2 (volume.restrict U))
    (hweak:∀φ:E n→ℝ,IsSmoothTestOn U φ →
      L.bilinearFormOn U u Du φ (fun i=>partialDeriv i φ)=
      ∫x in U,∑i:Fin n,F i x*partialDeriv i φ x)
    (v:H1ZeroSpace U):
    L.toAmbientBilinForm hU hbd (mkH1 hu).1 v.1=gradientRHSCLM F hF v.1:=by
  let D:=L.toAmbientBilinForm hU hbd (mkH1 hu).1-gradientRHSCLM F hF
  have htest(φ:E n→ℝ)(hφ:IsSmoothTestOn U φ):D (testToH1 U hφ).1=0:=by
    change L.bilinearFormOn U (ambientVal (mkH1 hu).1) (fun i=>ambientGrad (mkH1 hu).1 i)
      (ambientVal (testToH1 U hφ).1) (fun i=>ambientGrad (testToH1 U hφ).1 i)-
      gradientRHSCLM F hF (testToH1 U hφ).1=0
    have hval:(ambientVal (mkH1 hu).1:E n→ℝ)=ᵐ[volume.restrict U]u:=hu.1.coeFn_toLp
    have hgrad(i:Fin n):(ambientGrad (mkH1 hu).1 i:E n→ℝ)=ᵐ[volume.restrict U]Du i:=(hu.2 i).1.coeFn_toLp
    have htval:(ambientVal (testToH1 U hφ).1:E n→ℝ)=ᵐ[volume.restrict U]φ:=(hφ.memLp_restrict 2).coeFn_toLp
    have htgrad(i:Fin n):(ambientGrad (testToH1 U hφ).1 i:E n→ℝ)=ᵐ[volume.restrict U]partialDeriv i φ:=
      (hφ.memLp_partialDeriv_restrict i 2).coeFn_toLp
    rw [L.bilinearFormOn_congr hval hgrad htval htgrad,hweak φ hφ,gradientRHSCLM_test F hF hφ,sub_self]
  exact sub_eq_zero.mp (ambientCLM_zero_on_H1Zero D htest v)

private theorem integral_test_partial_zero {U:Set (E n)}{φ:E n→ℝ}
    (hφ:IsSmoothTestOn U φ)(i:Fin n):
    (∫x in U,partialDeriv i φ x)=0:=by
  have h:=hφ.integral_mul_partialDeriv_eq i (fun _=>1)
  simp only [one_mul] at h
  rw [h]
  have ht:IsC1TestOn U φ:=⟨hφ.contDiff_one,hφ.2.1,hφ.2.2⟩
  exact ht.integral_fderiv_eq_zero (μ:=volume) (stdBasis i)

/-- A constant vector forcing has zero divergence on every genuine
H¹₀ test. The finite-measure condition makes the constant an L² field. -/
theorem constant_gradient_rhs_zero {U:Set (E n)}[IsFiniteMeasure (volume.restrict U)]
    (c:Fin n→ℝ)(v:H1ZeroSpace U):
    gradientRHSCLM (fun i _=>c i) (fun _=>memLp_const _) v.1=0:=by
  apply ambientCLM_zero_on_H1Zero
  intro φ hφ
  rw [gradientRHSCLM_test]
  rw [integral_finsetSum _ (fun i _=>(hφ.memLp_partialDeriv_restrict i 2).integrable (by norm_num) |>.const_mul (c i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul,integral_test_partial_zero hφ i,mul_zero]

private theorem laplacian_bilinear_eq {U:Set (E n)}
    (u v:E n→ℝ)(Du Dv:Fin n→E n→ℝ):
    (negLaplacianOp n).bilinearFormOn U u Du v Dv=∫x in U,∑i:Fin n,Du i x*Dv i x:=by
  unfold DivergenceEllipticOp.bilinearFormOn
  apply integral_congr_ae
  filter_upwards with x
  simp only [bilinearIntegrand,negLaplacianOp,zero_mul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _=∑j:Fin n,if j=i then Du i x*Dv i x else 0:=by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:i=j
      · subst j;simp
      · simp [h,Ne.symm h]
    _=Du i x*Dv i x:=by simp

private theorem laplacian_ambient_eq {U:Set (E n)}(hU:MeasurableSet U)(u v:AmbientH1 U):
    (negLaplacianOp n).toAmbientBilinForm hU (negLaplacianOp_isBoundedCoeffsOn U) u v=
      ∫x in U,∑i:Fin n,ambientGrad u i x*ambientGrad v i x:=
  laplacian_bilinear_eq _ _ _ _

private theorem gradient_norm_sq {U:Set (E n)}
    (F:Fin n→Lp ℝ 2 (volume.restrict U)):
    ‖(WithLp.toLp 2 F:WithLp 2 (Fin n→Lp ℝ 2 (volume.restrict U)))‖^2=
      ∫x in U,∑i:Fin n,(F i x)^2:=by
  rw [PiLp.norm_sq_eq_of_L2,integral_finsetSum _ (fun i _=>(Lp.memLp (F i)).integrable_sq)]
  apply Finset.sum_congr rfl
  intro i _
  exact lp_norm_sq_eq_integral (F i)

private theorem gradient_norm_sq_of_memLp {U:Set (E n)}
    (F:Fin n→E n→ℝ)(hF:∀i,MemLp (F i) 2 (volume.restrict U)):
    ‖(WithLp.toLp 2 (fun i=>(hF i).toLp (F i)):WithLp 2 (Fin n→Lp ℝ 2 (volume.restrict U)))‖^2=
      ∫x in U,∑i:Fin n,(F i x)^2:=by
  rw [gradient_norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i:Fin n=>(hF i).coeFn_toLp)] with x hx
  simp [hx]

private theorem gradientRHS_scale {U:Set (E n)} (F:Fin n→E n→ℝ)
    (hF:∀i,MemLp (F i) 2 (volume.restrict U))(c:ℝ)
    (v:AmbientH1 U):
    gradientRHSCLM (fun i x=>c*F i x) (fun i=>(hF i).const_mul c) v=
      c*gradientRHSCLM F hF v:=by
  rw [gradientRHSCLM_apply,gradientRHSCLM_apply,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by ring

private theorem ambient_h1_grad {U:Set (E n)}(v:H1Space U):
    HasH1GradOn U (ambientVal v.1) (fun i=>ambientGrad v.1 i):=
  ⟨Lp.memLp _,fun i=>⟨Lp.memLp _,v.2 i⟩⟩

private theorem weak_harmonic_from_H1Zero {U:Set (E n)}(hU:MeasurableSet U)(v:H1Space U)
    (h:∀ψ:H1ZeroSpace U,(negLaplacianOp n).toAmbientBilinForm hU
      (negLaplacianOp_isBoundedCoeffsOn U) v.1 ψ.1=0):
    (negLaplacianOp n).IsWeakSolutionWithGradOn U (fun _=>0)
      (ambientVal v.1) (fun i=>ambientGrad v.1 i):=by
  refine ⟨ambient_h1_grad v,?_⟩
  intro φ hφ
  let ψ:H1ZeroSpace U:=⟨(testToH1 U hφ).1,testToH1_mem_H1ZeroSubmodule U hφ⟩
  have J:=h ψ
  change (negLaplacianOp n).bilinearFormOn U
    (ambientVal v.1) (fun i=>ambientGrad v.1 i) (ambientVal ψ.1) (fun i=>ambientGrad ψ.1 i)=0 at J
  have htval:(ambientVal ψ.1:E n→ℝ)=ᵐ[volume.restrict U]φ:=(hφ.memLp_restrict 2).coeFn_toLp
  have htgrad(i:Fin n):(ambientGrad ψ.1 i:E n→ℝ)=ᵐ[volume.restrict U]partialDeriv i φ:=(hφ.memLp_partialDeriv_restrict i 2).coeFn_toLp
  rw [(negLaplacianOp n).bilinearFormOn_congr EventuallyEq.rfl (fun _=>EventuallyEq.rfl) htval htgrad] at J
  refine ⟨(negLaplacianOp n).integrable_bilinearIntegrand hU (negLaplacianOp_isBoundedCoeffsOn U)
    (Lp.memLp _) (fun i=>Lp.memLp _) (hφ.memLp_restrict 2) (fun i=>hφ.memLp_partialDeriv_restrict i 2),
    ?_,?_⟩
  · simp
  · simpa using J

set_option maxHeartbeats 600000 in
/-- The actual scalar frozen-coefficient comparison on a Euclidean
ball. The corrective field belongs to H¹₀, so the native H¹
difference has the same boundary data. The genuine homogeneous
comparison and exact gradient-energy bound are returned. -/
theorem scalar_frozen_variational_comparison [NeZero n]
    (x0:E n){R:ℝ}(_hR:0<R)(a:E n→ℝ){M:ℝ}(_hM:0≤M)
    (ha:AEStronglyMeasurable a (volume.restrict (ball x0 R)))
    (hab:∀x∈ball x0 R,|a x|≤M)(ha0:0<a x0)
    (u:E n→ℝ)(Du F:Fin n→E n→ℝ)(hu:HasH1GradOn (ball x0 R) u Du)
    (hF:∀i,MemLp (F i) 2 (volume.restrict (ball x0 R)))
    (hweak:∀φ:E n→ℝ,IsSmoothTestOn (ball x0 R) φ →
      (∫x in ball x0 R,∑i:Fin n,a x*Du i x*partialDeriv i φ x)=
      ∫x in ball x0 R,∑i:Fin n,F i x*partialDeriv i φ x):
    let U:=ball x0 R
    let a0:=a x0
    let G:=fun i x=>F i x-F i x0+(a0-a x)*Du i x
    ∃w:H1ZeroSpace U,
      let v:=mkH1 hu-h1ZeroToH1 U w
      (∀ᵐ x∂volume.restrict U,u x=ambientVal v.1 x+ambientVal w.1 x) ∧
      (∀i:Fin n,∀ᵐ x∂volume.restrict U,Du i x=ambientGrad v.1 i x+ambientGrad w.1 i x) ∧
      (negLaplacianOp n).IsWeakSolutionWithGradOn U (fun _=>0)
        (ambientVal v.1) (fun i=>ambientGrad v.1 i) ∧
      (∀ψ:H1ZeroSpace U,a0*(∫x in U,∑i:Fin n,ambientGrad w.1 i x*ambientGrad ψ.1 i x)=
        ∫x in U,∑i:Fin n,G i x*ambientGrad ψ.1 i x) ∧
      a0^2*(∫x in U,∑i:Fin n,(ambientGrad w.1 i x)^2)≤∫x in U,∑i:Fin n,(G i x)^2:=by
  intro U a0 G
  have hU:MeasurableSet U:=measurableSet_ball
  have hUR:U⊆closedBall (0:E n) (‖x0‖+R):=by
    intro x hx
    have hxR:‖x-x0‖<R:=by simpa only [U,mem_ball,dist_eq_norm] using hx
    rw [mem_closedBall,dist_zero_right]
    calc ‖x‖=‖x-x0+x0‖:=by rw [sub_add_cancel]
         _≤‖x-x0‖+‖x0‖:=norm_add_le _ _
         _≤‖x0‖+R:=by linarith
  let:IsFiniteMeasure (volume.restrict U):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have ha0nz:a0≠0:=ha0.ne'
  have hcoeff:MemLp (fun x:E n=>a0-a x) ∞ (volume.restrict U):=by
    apply memLp_top_of_bound (aestronglyMeasurable_const.sub ha) (|a0|+M)
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (le_refl _) (hab x hx))
  have hG(i:Fin n):MemLp (G i) 2 (volume.restrict U):=
    ((hF i).sub (memLp_const _)).add (hcoeff.mul (hu.2 i).1)
  let Gs:=fun i x=>a0⁻¹*G i x
  have hGs(i:Fin n):MemLp (Gs i) 2 (volume.restrict U):=(hG i).const_mul _
  let L:=negLaplacianOp n
  let hbd:=negLaplacianOp_isBoundedCoeffsOn U
  have hcoerc:IsCoercive (L.toH1ZeroBilinForm hU hbd):=
    L.isCoercive_of_bounded_nonnegZeroOrder hU hUR (negLaplacianOp_isUniformlyEllipticOn U)
      hbd (fun _ _ _=>rfl) (fun _ _=>le_rfl)
  have hfrozen(φ:E n→ℝ)(hφ:IsSmoothTestOn U φ):
      L.bilinearFormOn U u Du φ (fun i=>partialDeriv i φ)=
        ∫x in U,∑i:Fin n,Gs i x*partialDeriv i φ x:=by
    let A:=fun x:E n=>∑i:Fin n,a x*Du i x*partialDeriv i φ x
    let D:=fun x:E n=>∑i:Fin n,Du i x*partialDeriv i φ x
    let B:=fun x:E n=>∑i:Fin n,F i x*partialDeriv i φ x
    let C:=fun x:E n=>∑i:Fin n,F i x0*partialDeriv i φ x
    have Ai:Integrable A (volume.restrict U):=
      integrable_finsetSum _ fun i _=>DivergenceEllipticOp.integrable_mul_bounded hU ha hab
        (hu.2 i).1 (hφ.memLp_partialDeriv_restrict i 2)
    have Di:Integrable D (volume.restrict U):=
      integrable_finsetSum _ fun i _=>(hu.2 i).1.integrable_mul (hφ.memLp_partialDeriv_restrict i 2)
    have Bi:Integrable B (volume.restrict U):=
      integrable_finsetSum _ fun i _=>(hF i).integrable_mul (hφ.memLp_partialDeriv_restrict i 2)
    have Ci:Integrable C (volume.restrict U):=
      integrable_finsetSum _ fun i _=>((memLp_const (F i x0):MemLp (fun _:E n=>F i x0) 2 (volume.restrict U))).integrable_mul
        (hφ.memLp_partialDeriv_restrict i 2)
    have hC:(∫x in U,C x)=0:=by
      unfold C
      have hi(i:Fin n):Integrable (fun x=>F i x0*partialDeriv i φ x) (volume.restrict U):=
        ((memLp_const (F i x0):MemLp (fun _:E n=>F i x0) 2 (volume.restrict U))).integrable_mul
          (hφ.memLp_partialDeriv_restrict i 2)
      rw [integral_finsetSum _ (fun i _=>hi i)]
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_const_mul,integral_test_partial_zero hφ i,mul_zero]
    have hEq:(fun x:E n=>∑i:Fin n,G i x*partialDeriv i φ x)=
        fun x=>B x-C x+a0*D x-A x:=by
      funext x
      unfold G B C D A
      simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      ring
    have hGint:(∫x in U,∑i:Fin n,G i x*partialDeriv i φ x)=a0*(∫x in U,D x):=by
      rw [hEq]
      have H:(∫x in U,B x-C x+a0*D x-A x)=
          (∫x in U,B x)-(∫x in U,C x)+a0*(∫x in U,D x)-(∫x in U,A x):=by
        calc
          _=(∫x in U,B x-C x+a0*D x)-(∫x in U,A x):=integral_sub ((Bi.sub Ci).add (Di.const_mul _)) Ai
          _=_:=by rw [show (∫x in U,B x-C x+a0*D x)=(∫x in U,B x-C x)+(∫x in U,a0*D x) from integral_add (Bi.sub Ci) (Di.const_mul _),
            integral_sub Bi Ci,integral_const_mul]
      have hab0:(∫x in U,A x)=∫x in U,B x:=hweak φ hφ
      rw [H,hC,hab0]
      ring
    rw [laplacian_bilinear_eq]
    have E:(fun x:E n=>∑i:Fin n,Gs i x*partialDeriv i φ x)=fun x=>a0⁻¹*∑i:Fin n,G i x*partialDeriv i φ x:=by
      funext x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold Gs
      ring
    rw [E,integral_const_mul,hGint]
    change (∫x in U,D x)=a0⁻¹*(a0*(∫x in U,D x))
    rw [←mul_assoc,inv_mul_cancel₀ ha0nz,one_mul]
  have hufrozen(ψ:H1ZeroSpace U):
      L.toAmbientBilinForm hU hbd (mkH1 hu).1 ψ.1=gradientRHSCLM Gs hGs ψ.1:=
    weak_gradient_rhs_to_H1Zero hU hbd hu Gs hGs hfrozen ψ
  let RHS:= (gradientRHSCLM Gs hGs).comp (h1ZeroToAmbient U)
  obtain ⟨w,hw,_⟩:=L.existsUnique_weakSolution_of_isCoercive hU hbd hcoerc RHS
  have hwA(ψ:H1ZeroSpace U):
      L.toAmbientBilinForm hU hbd w.1 ψ.1=gradientRHSCLM Gs hGs ψ.1:=by
    have H:=hw ψ
    rw [toH1ZeroBilinForm_apply] at H
    exact H
  let v:=mkH1 hu-h1ZeroToH1 U w
  have hvzero(ψ:H1ZeroSpace U):L.toAmbientBilinForm hU hbd v.1 ψ.1=0:=by
    change L.toAmbientBilinForm hU hbd ((mkH1 hu).1-w.1) ψ.1=0
    rw [map_sub,sub_apply,hufrozen ψ,hwA ψ,sub_self]
  have hvharm:=weak_harmonic_from_H1Zero hU v hvzero
  have hcorrection(ψ:H1ZeroSpace U):
      a0*(∫x in U,∑i:Fin n,ambientGrad w.1 i x*ambientGrad ψ.1 i x)=
        ∫x in U,∑i:Fin n,G i x*ambientGrad ψ.1 i x:=by
    have H:=hwA ψ
    rw [laplacian_ambient_eq,gradientRHS_scale G hG a0⁻¹,gradientRHSCLM_apply G hG] at H
    rw [H,←mul_assoc,mul_inv_cancel₀ ha0nz,one_mul]
  have hsum:(v+h1ZeroToH1 U w)=mkH1 hu:=by unfold v;abel
  have hva:ambientVal (mkH1 hu).1=ambientVal v.1+ambientVal w.1:=by rw [←hsum];rfl
  have hga(i:Fin n):ambientGrad (mkH1 hu).1 i=ambientGrad v.1 i+ambientGrad w.1 i:=by rw [←hsum];rfl
  have hvAE:(fun x:E n=>u x)=ᵐ[volume.restrict U](fun x=>ambientVal v.1 x+ambientVal w.1 x):=by
    have H:(ambientVal (mkH1 hu).1:E n→ℝ)=ᵐ[volume.restrict U]u:=hu.1.coeFn_toLp
    exact H.symm.trans (by rw [hva];exact Lp.coeFn_add _ _)
  have hgAE(i:Fin n):(fun x:E n=>Du i x)=ᵐ[volume.restrict U](fun x=>ambientGrad v.1 i x+ambientGrad w.1 i x):=by
    have H:(ambientGrad (mkH1 hu).1 i:E n→ℝ)=ᵐ[volume.restrict U]Du i:=(hu.2 i).1.coeFn_toLp
    exact H.symm.trans (by rw [hga];exact Lp.coeFn_add _ _)
  let W:=WithLp.snd w.1
  let V:=WithLp.toLp 2 (fun i=>(hG i).toLp (G i))
  have hwNorm:‖W‖^2=∫x in U,∑i:Fin n,(ambientGrad w.1 i x)^2:=
    gradient_norm_sq _
  have hVNorm:‖V‖^2=∫x in U,∑i:Fin n,(G i x)^2:=gradient_norm_sq_of_memLp G hG
  have hInner:inner ℝ V W=∫x in U,∑i:Fin n,G i x*ambientGrad w.1 i x:=gradientRHSCLM_apply G hG w.1
  have henergy:a0*‖W‖^2=inner ℝ V W:=by
    rw [hwNorm,hInner]
    simpa only [pow_two] using hcorrection w
  have hn:a0*‖W‖≤‖V‖:=by
    by_cases hW:‖W‖=0
    · rw [hW,mul_zero];exact norm_nonneg _
    · have H:=real_inner_le_norm V W
      rw [←henergy] at H
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg W) (Ne.symm hW))
      simpa only [pow_two,mul_assoc] using H
  have he:a0^2*‖W‖^2≤‖V‖^2:=by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg ha0.le (norm_nonneg W)) hn 2
  rw [hwNorm,hVNorm] at he
  exact ⟨w,hvAE,hgAE,hvharm,hcorrection,he⟩

end TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
end
