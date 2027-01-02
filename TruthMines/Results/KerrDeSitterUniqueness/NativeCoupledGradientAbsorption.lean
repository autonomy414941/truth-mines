/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatKernelHolder
import Mathlib.Tactic

/-! # Two-parameter absorption for the coupled local gradient system

The algebraic step of Theorem D in the unit-window blueprint. The two
radii are chosen separately as functions of the two weighted gradients.
Small oscillation in the second field, rather than a smallness assumption
on either gradient, closes the argument.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem coupled_gradient_absorption {C:ℝ}(hC:0≤C):
    ∃ εcap>0,∃K≥0,∀ ε A B:ℝ,
      0≤ε→ε≤εcap→0≤A→0≤B→
      (∀θ:ℝ,0<θ→θ≤1/2→
        A≤C*(1/θ+θ^(3/5:ℝ)*A+θ*B^2))→
      (∀θ:ℝ,0<θ→θ≤1/2→
        B≤C*(ε/θ+θ^(3/5:ℝ)*B+θ*A*B))→
      A≤K ∧ B≤K*ε:=by
  have hcont:Continuous (fun x:ℝ=>C*x^(3/5:ℝ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _=>Or.inr (by norm_num)))
  obtain ⟨δ,hδ,hmod⟩:=Metric.continuousAt_iff.mp hcont.continuousAt (1/4) (by norm_num)
  let η:=min (δ/2) (min (1/2) (1/(4*(C+1))))
  have hη:0<η:=by dsimp[η];positivity
  have hηhalf:η≤1/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hηsmall:η≤1/(4*(C+1)):=(min_le_right _ _).trans (min_le_right _ _)
  have hηC:C*η≤1/4:=by
    have H:η*(4*(C+1))≤1:=(le_div_iff₀ (by positivity)).1 hηsmall
    nlinarith
  have hηδ:dist η (0:ℝ)<δ:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos hη]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηpow:C*η^(3/5:ℝ)≤1/4:=by
    have H:=hmod hηδ
    simp only [Real.zero_rpow (by norm_num : (3/5:ℝ)≠0),mul_zero,
      Real.dist_eq,sub_zero] at H
    exact (le_abs_self _).trans H.le
  let a:=2*C*(1/η+η)
  let b:=2*C/η
  have ha:0≤a:=by dsimp[a];positivity
  have hb:0≤b:=by dsimp[b];positivity
  let εcap:=min 1 (1/(2*(a*b+1)))
  have hεcap:0<εcap:=by dsimp[εcap];positivity
  let M:=2*a*(1+b)
  let K:=max M (b*(1+M))
  have hM:0≤M:=by dsimp[M];positivity
  have hK:0≤K:=hM.trans (le_max_left _ _)
  refine ⟨εcap,hεcap,K,hK,?_⟩
  intro ε A B hε hε' hA hB h1 h2
  have hε1:ε≤1:=hε'.trans (min_le_left _ _)
  have hεab:a*b*ε≤1/2:=by
    have HH:ε≤1/(2*(a*b+1)):=hε'.trans (min_le_right _ _)
    have H:ε*(2*(a*b+1))≤1:=(le_div_iff₀ (by positivity)).1 HH
    nlinarith
  let θ:=η/(1+B)
  have hθ:0<θ:=by dsimp[θ];positivity
  have hθη:θ≤η:=div_le_self hη.le (by linarith)
  have hθpow:C*θ^(3/5:ℝ)≤1/4:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ.le hθη (by norm_num)) hC).trans hηpow
  have hθinv:1/θ=(1+B)/η:=by dsimp[θ];field_simp
  have hθB:θ*B^2≤η*B:=by
    dsimp[θ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<1+B)).2
    nlinarith
  have HA:=h1 θ hθ (hθη.trans hηhalf)
  have HA':A≤a*(1+B):=by
    rw [hθinv, mul_add,mul_add,←mul_assoc C _ A] at HA
    have H1:C*θ^(3/5:ℝ)*A≤A/4:=by nlinarith [mul_le_mul_of_nonneg_right hθpow hA]
    have H2:C*(θ*B^2)≤C*(η*B):=mul_le_mul_of_nonneg_left hθB hC
    have H3:0≤C*((1+B)/η):=by positivity
    have H4:0≤C*(η*B):=by positivity
    dsimp[a]
    have H5:C*((1+B)/η)+C*(η*B)≤C*(1/η+η)*(1+B):=by
      have E: C*((1+B)/η)+C*(η*B)=C*(1/η+η)*(1+B)-C*η :=by ring
      rw [E]
      exact sub_le_self _ (mul_nonneg hC hη.le)
    rw [show 2*C*(1/η+η)*(1+B)=2*(C*(1/η+η)*(1+B)) by ring]
    linarith only [HA,H1,H2,H3,H4,H5]
  let θ':=η/(1+A)
  have hθ':0<θ':=by dsimp[θ'];positivity
  have hθ'η:θ'≤η:=div_le_self hη.le (by linarith)
  have hθ'pow:C*θ'^(3/5:ℝ)≤1/4:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ'.le hθ'η (by norm_num)) hC).trans hηpow
  have hθ'i:ε/θ'=ε*(1+A)/η:=by dsimp[θ'];field_simp
  have hθ'A:θ'*A≤η:=by
    dsimp[θ'];rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0<1+A)).2 (by nlinarith)
  have HB:=h2 θ' hθ' (hθ'η.trans hηhalf)
  have HB':B≤b*ε*(1+A):=by
    rw [hθ'i,mul_add,mul_add,←mul_assoc C _ B] at HB
    have H1:C*θ'^(3/5:ℝ)*B≤B/4:=by nlinarith [mul_le_mul_of_nonneg_right hθ'pow hB]
    have H2:C*(θ'*A)≤1/4:=(mul_le_mul_of_nonneg_left hθ'A hC).trans hηC
    have H3:C*(θ'*A*B)≤B/4:=by
      rw [←mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right H2 hB]
    dsimp[b]
    rw [show 2*C/η*ε*(1+A)=2*(C*(ε*(1+A)/η)) by ring]
    linarith only [HB,H1,H3]
  have HA1:A≤a*(1+b*ε*(1+A)):=
    HA'.trans (mul_le_mul_of_nonneg_left ((add_le_add (le_refl 1) HB')) ha)
  have Hε:A*(a*b*ε)≤A/2:=by
    have H:=mul_le_mul_of_nonneg_left hεab hA
    convert H using 1; ring
  have HBε:a*b*ε≤a*b:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε1 (mul_nonneg ha hb)
  have HAM:A≤M:=by
    have H: a*(1+b*ε*(1+A))=a+a*b*ε+A*(a*b*ε):=by ring
    rw [H] at HA1
    dsimp[M]
    nlinarith only [HA1,Hε,HBε]
  have HBM:b*ε*(1+A)≤b*ε*(1+M):=mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) HAM) (mul_nonneg hb hε)
  refine ⟨HAM.trans (le_max_left _ _),HB'.trans (HBM.trans ?_)⟩
  rw [show b*ε*(1+M)=b*(1+M)*ε by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
