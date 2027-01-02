/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftWeightedNewton
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftNewtonSmallness
import Mathlib.Tactic

/-! # Simultaneously small local physical source kernel masses

Unweighted flat L3/2 potential and L5 gradient moments imply ordinary
integrability and arbitrarily small critical and inverse-kernel masses
on a common sufficiently small lifted radius. In particular the weighted
Newton source uses only one actual inverse radial coordinate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def flatPotentialMomentFive (V:Euclidean 2→ℝ):ℝ≥0∞:=
  ∫⁻ y,(ENNReal.ofReal (V y))^(5:ℝ)

private theorem ordinary_kernel_mass_of_lintegral {n:ℕ}{f:Euclidean n→ℝ}{D:Set (Euclidean n)}
    (hf:Measurable f)(hf0:∀z,0≤f z){ε:ℝ}(hε:0≤ε)
    (h:(∫⁻ x in D,ENNReal.ofReal (f x))≤ENNReal.ofReal ε):
    IntegrableOn f D ∧ (∫ x in D,f x)≤ε:=by
  have hi:IntegrableOn f D:=⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 h

theorem flatLift_threeHalves_five_source_mass_smallness {n p:ℕ}{i:Fin 2}
    {C W M N ε:ℝ}(hC:0≤C)(_hW:0≤W)(hM:0≤M)(hN:0≤N)(hε:0<ε)
    {projection:Euclidean n→Euclidean 2}(hproj:Measurable projection)
    (hcoord:∀x,0≤projection x i)
    (hker:HasFlatLiftKernelBounds projection p C)
    (hwei:HasFlatLiftWeightedNewtonBound projection p i W):
    ∃R>0,∀(V F:Euclidean 2→ℝ),Measurable V→Measurable F→
      (∀z,0≤V z)→(∀z,0≤F z)→
      flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      flatPotentialMomentFive F≤ENNReal.ofReal N→
      ∀ (c : Euclidean n) (r : ℝ), 0 < r → r ≤ R →
      (IntegrableOn (fun x=>(‖c-x‖^p)⁻¹*V (projection x)) (ball c r)∧
        (∫ x in ball c r,(‖c-x‖^p)⁻¹*V (projection x))≤ε)∧
      (IntegrableOn (fun x=>(‖c-x‖^(p+1))⁻¹*F (projection x)) (ball c r)∧
        (∫ x in ball c r,(‖c-x‖^(p+1))⁻¹*F (projection x))≤ε)∧
      (IntegrableOn (fun x=>(‖c-x‖^p)⁻¹*(projection x i)⁻¹*F (projection x)) (ball c r)∧
        (∫ x in ball c r,(‖c-x‖^p)⁻¹*(projection x i)⁻¹*F (projection x))≤ε):=by
  let D:=max C W
  have hD:0≤D:=hC.trans (le_max_left _ _)
  let P:ℝ:=(1+3)^(3:ℝ)*euclideanSurfaceMass 2
  have hS:0<euclideanSurfaceMass 2:=euclideanSurfaceMass_pos (by norm_num)
  have hP:0≤P:=by dsimp[P];positivity
  let Φ:=fun r:ℝ=>C*M^(1/(3/2):ℝ)*(P*r^2)^(1/3:ℝ)
  let Ψ:=fun r:ℝ=>D*N^(1/5:ℝ)*
    (euclideanSurfaceMass 2*(r^(2-5/4:ℝ)/(2-5/4)))^(1/(5/4):ℝ)
  have hΦ:Continuous Φ:=
    continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).rpow_const (fun _=>Or.inr (by norm_num)))
  have hΨ:Continuous Ψ:=by
    unfold Ψ
    exact continuous_const.mul ((continuous_const.mul
      ((continuous_id.rpow_const (fun _=>Or.inr (by norm_num))).div_const _)).rpow_const
        (fun _=>Or.inr (by norm_num)))
  have hΦ0:Φ 0=0:=by
    dsimp[Φ]
    rw [show (0:ℝ)^2=0 by norm_num,mul_zero,Real.zero_rpow (by norm_num : (1/3:ℝ)≠0),mul_zero]
  have hΨ0:Ψ 0=0:=by
    dsimp[Ψ]
    rw [Real.zero_rpow (by norm_num : (2-5/4:ℝ)≠0),zero_div,mul_zero,
      Real.zero_rpow (by norm_num : (1/(5/4):ℝ)≠0),mul_zero]
  obtain ⟨δ,hδ,Hδ⟩:=Metric.continuousAt_iff.mp (hΦ.add hΨ).continuousAt ε hε
  refine ⟨δ/2,by positivity,?_⟩
  intro V F hVm hFm hV0 hF0 hV hF c r hr hrR
  have hrδ:dist r (0:ℝ)<δ:=by rw [Real.dist_eq,sub_zero,abs_of_pos hr];linarith
  have H:=Hδ hrδ
  rw [show (Φ+Ψ) 0=0 by simp only [Pi.add_apply,hΦ0,hΨ0,add_zero],Real.dist_eq,sub_zero] at H
  have hTotal:Φ r+Ψ r≤ε:=(le_abs_self _).trans H.le
  have hΦr:0≤Φ r:=by dsimp[Φ];positivity
  have hΨr:0≤Ψ r:=by dsimp[Ψ];positivity
  have hΦε:Φ r≤ε:=by linarith
  have hΨε:Ψ r≤ε:=by linarith
  let f:=fun y=>ENNReal.ofReal (V y)
  let g:=fun y=>ENNReal.ofReal (F y)
  have hf:Measurable f:=hVm.ennreal_ofReal
  have hg:Measurable g:=hFm.ennreal_ofReal
  have hpq:(3/2:ℝ).HolderConjugate 3:=by rw [Real.holderConjugate_iff];norm_num
  have hpq':(5:ℝ).HolderConjugate (5/4):=by rw [Real.holderConjugate_iff];norm_num
  have hlog:ENNReal.ofReal C*positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (flatLogKernel r y)) (projection c)≤ENNReal.ofReal (Φ r):=by
    have H0:=flatLogKernel_holder hpq hr hf (projection c)
    calc
      _≤ENNReal.ofReal C*((∫⁻ y,f y^(3/2:ℝ))^(1/(3/2):ℝ)*
        (ENNReal.ofReal (P*r^2))^(1/3:ℝ)):=by gcongr
      _≤ENNReal.ofReal C*((ENNReal.ofReal M)^(1/(3/2):ℝ)*
        (ENNReal.ofReal (P*r^2))^(1/3:ℝ)):=by gcongr;exact hV
      _=_:=by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hP (sq_nonneg r)) (by norm_num),
          ←ENNReal.ofReal_mul (Real.rpow_nonneg hM _),←ENNReal.ofReal_mul hC]
        dsimp[Φ]
        congr 1;ring
  let J:=positiveEuclideanConvolution g (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c)
  have hInv:ENNReal.ofReal D*J≤ENNReal.ofReal (Ψ r):=by
    have H0:=flatInverseKernel_holder hpq' (by norm_num) hr hg (projection c)
    have hbase:0≤euclideanSurfaceMass 2*(r^(2-5/4:ℝ)/(2-5/4)):=by positivity
    calc
      _≤ENNReal.ofReal D*((∫⁻ y,g y^(5:ℝ))^(1/5:ℝ)*
        (ENNReal.ofReal (euclideanSurfaceMass 2*(r^(2-5/4:ℝ)/(2-5/4))))^(1/(5/4):ℝ)):=by
          dsimp[J];gcongr
      _≤ENNReal.ofReal D*((ENNReal.ofReal N)^(1/5:ℝ)*
        (ENNReal.ofReal (euclideanSurfaceMass 2*(r^(2-5/4:ℝ)/(2-5/4))))^(1/(5/4):ℝ)):=by gcongr;exact hF
      _=_:=by
        rw [ENNReal.ofReal_rpow_of_nonneg hN (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hbase (by norm_num),
          ←ENNReal.ofReal_mul (Real.rpow_nonneg hN _),←ENNReal.ofReal_mul hD]
        dsimp[Ψ]
        congr 1;ring
  have hA0:∀x:Euclidean n,0≤(‖c-x‖^p)⁻¹:=fun x=>inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  have hA1:∀x:Euclidean n,0≤(‖c-x‖^(p+1))⁻¹:=fun x=>inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  have hA2:∀x:Euclidean n,0≤(projection x i)⁻¹:=fun x=>inv_nonneg.mpr (hcoord x)
  have hm0:Measurable (fun x:Euclidean n=>(‖c-x‖^p)⁻¹):=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv
  have hm1:Measurable (fun x:Euclidean n=>(‖c-x‖^(p+1))⁻¹):=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv
  have hm2:Measurable (fun x:Euclidean n=>(projection x i)⁻¹):=
    (((EuclideanSpace.proj i).continuous.measurable.comp hproj)).inv
  refine ⟨?_,?_,?_⟩
  · apply ordinary_kernel_mass_of_lintegral (f:=fun x=>(‖c-x‖^p)⁻¹*V (projection x)) (hm0.mul (hVm.comp hproj))
      (fun x=>mul_nonneg (hA0 x) (hV0 _)) hε.le
    have E(x:Euclidean n):ENNReal.ofReal ((‖c-x‖^p)⁻¹*V (projection x))=
        ENNReal.ofReal ((‖c-x‖^p)⁻¹)*f (projection x):=ENNReal.ofReal_mul (hA0 x)
    simp_rw [E]
    exact ((hker c r f hf).1.trans hlog).trans (ENNReal.ofReal_le_ofReal hΦε)
  · apply ordinary_kernel_mass_of_lintegral (f:=fun x=>(‖c-x‖^(p+1))⁻¹*F (projection x)) (hm1.mul (hFm.comp hproj))
      (fun x=>mul_nonneg (hA1 x) (hF0 _)) hε.le
    have E(x:Euclidean n):ENNReal.ofReal ((‖c-x‖^(p+1))⁻¹*F (projection x))=
        ENNReal.ofReal ((‖c-x‖^(p+1))⁻¹)*g (projection x):=ENNReal.ofReal_mul (hA1 x)
    simp_rw [E]
    refine ((hker c r g hg).2.trans ?_).trans (ENNReal.ofReal_le_ofReal hΨε)
    exact ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left C W)) bot_le :
      ENNReal.ofReal C*J≤ENNReal.ofReal D*J).trans hInv)
  · apply ordinary_kernel_mass_of_lintegral (f:=fun x=>(‖c-x‖^p)⁻¹*(projection x i)⁻¹*F (projection x)) ((hm0.mul hm2).mul (hFm.comp hproj))
      (fun x=>mul_nonneg (mul_nonneg (hA0 x) (hA2 x)) (hF0 _)) hε.le
    have E(x:Euclidean n):ENNReal.ofReal ((‖c-x‖^p)⁻¹*(projection x i)⁻¹*F (projection x))=
        ENNReal.ofReal ((‖c-x‖^p)⁻¹)*ENNReal.ofReal ((projection x i)⁻¹)*g (projection x):=by
      rw [ENNReal.ofReal_mul (mul_nonneg (hA0 x) (hA2 x)),ENNReal.ofReal_mul (hA0 x)]
    simp_rw [E]
    refine ((hwei c r g hg).trans ?_).trans (ENNReal.ofReal_le_ofReal hΨε)
    exact ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right C W)) bot_le :
      ENNReal.ofReal W*J≤ENNReal.ofReal D*J).trans hInv)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
