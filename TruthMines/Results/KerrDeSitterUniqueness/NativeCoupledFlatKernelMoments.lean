/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialFlatKernelMasses
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenDivergence
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxialFlatKernelMasses
import Mathlib.Tactic

/-! # Actual gradient-kernel masses for the coupled system

The projected drift and Newton gradient are controlled in ordinary flat
L5. Hölder with conjugate exponents 5/4 and 5/3 yields, respectively,
the radius powers 3/5 and 1/5 for the first and second moments.
These are the kernel bounds in Theorem D of the unit-window blueprint.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def inverseGradientKernel {p:ℕ}(c x:Euclidean (p+2)):ℝ :=
  (‖c-x‖^(p+1))⁻¹

theorem inverseGradientKernel_nonneg {p:ℕ}(c x:Euclidean (p+2)):
    0 ≤ inverseGradientKernel c x:=by unfold inverseGradientKernel;positivity

theorem inverseGradientKernel_measurable {p:ℕ}(c:Euclidean (p+2)):
    Measurable (inverseGradientKernel c):=
  ((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv

theorem inverseGradientKernel_integral {p:ℕ}(c:Euclidean (p+2)){r:ℝ}(hr:0<r):
    IntegrableOn (inverseGradientKernel c) (ball c r) ∧
      (∫ x in ball c r,inverseGradientKernel c x)=euclideanSurfaceMass (p+2)*r:=by
  have hi:IntegrableOn (inverseGradientKernel c) (ball c r):=by
    change IntegrableOn (fun x=>(‖c-x‖^(p+1))⁻¹) (ball c r)
    simpa [norm_sub_rev] using
      (greenInvGradient_integrable (p:=p) hr (f:=fun _:Euclidean (p+2)=>1)
        continuous_const c)
  refine ⟨hi,?_⟩
  let b:ℝ:= -((p+1:ℕ):ℝ)
  have hb:((p+2:ℕ):ℝ)+b=1:=by dsimp[b];push_cast;ring
  have H:= (radialPower_inner (n:=p+2) (by omega) hr (b:=b) (by rw [hb];norm_num)).2
  rw [hb,Real.rpow_one,div_one] at H
  have E:radialPower (n:=p+2) (Ioo 0 r) b=
      (ball (0:Euclidean (p+2)) r).indicator (inverseGradientKernel (0:Euclidean (p+2))):=by
    funext x
    by_cases hx:x∈ball (0:Euclidean (p+2)) r
    · rw [indicator_of_mem hx]
      by_cases h0:x=0
      · subst x;simp [radialPower,inverseGradientKernel]
      · rw [radialPower,indicator_of_mem (show ‖x‖∈Ioo 0 r from
          ⟨norm_pos_iff.mpr h0,mem_ball_zero_iff.mp hx⟩)]
        unfold inverseGradientKernel b
        rw [zero_sub,norm_neg,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
    · rw [indicator_of_notMem hx,radialPower,indicator_of_notMem (fun h=>hx (mem_ball_zero_iff.mpr h.2))]
  rw [E,integral_indicator measurableSet_ball] at H
  rw [←H,←euclidean_integral_ball_translate (inverseGradientKernel c) c r]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  simp [inverseGradientKernel]

/-- Exact Hölder estimate for the inverse kernel under any genuine
flat projection bound (only the gradient-kernel part is used). -/
theorem flatLift_inverse_kernel_moment {n k:ℕ}{projection:Euclidean n→Euclidean 2}
    (hproj:Measurable projection){C N a q r:ℝ}(hC:0≤C)(hN:0≤N)
    (hker:∀(c:Euclidean n)(r:ℝ)(f:Euclidean 2→ℝ≥0∞),Measurable f→
      (∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^k)⁻¹)*f (projection y))≤
        ENNReal.ofReal C * positiveEuclideanConvolution f
          (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c))
    (haq:a.HolderConjugate q)(hq: q<2)(hr:0<r)
    (F:Euclidean 2→ℝ)(hF:Measurable F)(hF0:∀x,0≤F x)
    (hM:(∫⁻ x,(ENNReal.ofReal (F x))^a)≤ENNReal.ofReal N)(c:Euclidean n):
    let A:=C*N^(1/a)*(euclideanSurfaceMass 2/(2-q))^(1/q)
    IntegrableOn (fun x=>(‖c-x‖^k)⁻¹*F (projection x)) (ball c r) ∧
      (∫ x in ball c r,(‖c-x‖^k)⁻¹*F (projection x))≤A*r^((2-q)/q):=by
  dsimp only
  have hs:0<euclideanSurfaceMass 2:=euclideanSurfaceMass_pos (by norm_num)
  have hp:0<q:=haq.symm.pos
  have ha:0<a:=haq.pos
  have hP:0≤euclideanSurfaceMass 2*(r^(2-q)/(2-q)):=by positivity
  have hD:0≤C*N^(1/a)*(euclideanSurfaceMass 2/(2-q))^(1/q)*r^((2-q)/q):=by positivity
  let f:=fun x=>ENNReal.ofReal (F x)
  have hf:Measurable f:=hF.ennreal_ofReal
  have hK(x:Euclidean n):0≤(‖c-x‖^k)⁻¹:=by positivity
  apply ordinary_kernel_mass_of_lintegral (f:=fun x=>(‖c-x‖^k)⁻¹*F (projection x))
    ((((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv).mul (hF.comp hproj))
    (fun x=>mul_nonneg (hK x) (hF0 _)) hD
  have E(x:Euclidean n):ENNReal.ofReal ((‖c-x‖^k)⁻¹*F (projection x))=
      ENNReal.ofReal ((‖c-x‖^k)⁻¹)*f (projection x):=ENNReal.ofReal_mul (hK x)
  simp_rw [E]
  refine (hker c r f hf).trans ?_
  have H:=flatInverseKernel_holder haq hq hr hf (projection c)
  calc
    _≤ENNReal.ofReal C*((∫⁻ y,f y^a)^(1/a)*
      (ENNReal.ofReal (euclideanSurfaceMass 2*(r^(2-q)/(2-q))))^(1/q)):=by gcongr
    _≤ENNReal.ofReal C*((ENNReal.ofReal N)^(1/a)*
      (ENNReal.ofReal (euclideanSurfaceMass 2*(r^(2-q)/(2-q))))^(1/q)):=by gcongr
    _=_:=by
      rw [ENNReal.ofReal_rpow_of_nonneg hN (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hP (by positivity),
        ←ENNReal.ofReal_mul (Real.rpow_nonneg hN _),←ENNReal.ofReal_mul hC]
      congr 1
      rw [show euclideanSurfaceMass 2*(r^(2-q)/(2-q))=
        (euclideanSurfaceMass 2/(2-q))*r^(2-q) by ring,
        Real.mul_rpow (by positivity : 0≤euclideanSurfaceMass 2/(2-q)) (Real.rpow_nonneg hr.le _),
        ←Real.rpow_mul hr.le]
      ring_nf

theorem flatLift_coupled_masses {p:ℕ}{projection:Euclidean (p+2)→Euclidean 2}
    (hproj:Measurable projection){C N:ℝ}(hC:0≤C)(hN:0≤N)
    (hker:∀(c:Euclidean (p+2))(r:ℝ)(f:Euclidean 2→ℝ≥0∞),Measurable f→
      (∫⁻ y in ball c r,ENNReal.ofReal (inverseGradientKernel c y)*f (projection y))≤
        ENNReal.ofReal C * positiveEuclideanConvolution f
          (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c)):
    ∃K≥0,∀ (F:Euclidean 2→ℝ),Measurable F→(∀x,0≤F x)→
      flatPotentialMomentFive F≤ENNReal.ofReal N→
      ∀ (c:Euclidean (p+2))(r:ℝ),0 < r → r ≤ 1→
        (IntegrableOn (fun x=>inverseGradientKernel c x*F (projection x)) (ball c r) ∧
        (∫ x in ball c r,inverseGradientKernel c x*F (projection x))≤K*r^(3/5:ℝ)) ∧
        (IntegrableOn (fun x=>inverseGradientKernel c x*(F (projection x))^2) (ball c r) ∧
        (∫ x in ball c r,inverseGradientKernel c x*(F (projection x))^2)≤K):=by
  let A:=C*N^(1/5:ℝ)*(euclideanSurfaceMass 2/(2-5/4))^(1/(5/4):ℝ)
  let B:=C*N^(1/(5/2):ℝ)*(euclideanSurfaceMass 2/(2-5/3))^(1/(5/3):ℝ)
  have hs:0<euclideanSurfaceMass 2:=euclideanSurfaceMass_pos (by norm_num)
  have hA:0≤A:=by dsimp[A];positivity
  have hB:0≤B:=by dsimp[B];positivity
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro F hF hF0 hM c r hr hr1
  have hp1:(5:ℝ).HolderConjugate (5/4):=by rw [Real.holderConjugate_iff];norm_num
  have hp2:(5/2:ℝ).HolderConjugate (5/3):=by rw [Real.holderConjugate_iff];norm_num
  have H1:=flatLift_inverse_kernel_moment hproj hC hN hker hp1 (by norm_num) hr F hF hF0 hM c
  have hM2:(∫⁻ x, (ENNReal.ofReal ((F x)^2))^(5/2:ℝ))≤ENNReal.ofReal N:=by
    change (∫⁻ x,(ENNReal.ofReal (F x))^(5:ℝ))≤ENNReal.ofReal N at hM
    convert hM using 1
    apply lintegral_congr
    intro x
    rw [show (F x)^2=(F x)^(2:ℝ) by norm_num,←ENNReal.ofReal_rpow_of_nonneg (hF0 x) (by norm_num),
      ←ENNReal.rpow_mul]
    norm_num
  have H2:=flatLift_inverse_kernel_moment hproj hC hN hker hp2 (by norm_num) hr
    (fun x=>F x^2) (hF.pow_const 2) (fun x=>sq_nonneg _) hM2 c
  refine ⟨⟨H1.1,?_⟩,⟨H2.1,?_⟩⟩
  · have E:((2-5/4)/(5/4):ℝ)=3/5:=by norm_num
    exact (H1.2.trans_eq (by rw [E])).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) (Real.rpow_nonneg hr.le _))
  · have E:((2-5/3)/(5/3):ℝ)=1/5:=by norm_num
    refine H2.2.trans_eq (by rw [E]) |>.trans ?_
    exact (mul_le_of_le_one_right hB (Real.rpow_le_one hr.le hr1 (by norm_num))).trans (le_max_right _ _)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
