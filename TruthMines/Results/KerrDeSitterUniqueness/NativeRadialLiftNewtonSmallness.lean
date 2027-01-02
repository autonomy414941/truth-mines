/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftFlatKernelBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanNewtonHarnack
import Mathlib.Tactic

/-! # Unweighted local L3/2 source mass gives a uniform Newton radius

The flat potential here may be the zero extension of a *local window*.
Only its unweighted two-dimensional moment is used. No global moment
of the original physical field, weight class, or modulus bound is
assumed. The genuine lifted critical kernel is logarithmic in the
two meridional coordinates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def flatPotentialMomentThreeHalves (V:Euclidean 2→ℝ):ℝ≥0∞:=
  ∫⁻ y,(ENNReal.ofReal (V y))^(3/2:ℝ)

theorem euclideanNewtonSmallness_pos {p:ℕ}(hp:0<p):0<euclideanNewtonSmallness p:=by
  unfold euclideanNewtonSmallness
  have H:=euclideanSurfaceMass_pos (n:=p+2) (by omega)
  have hp':0<(p:ℝ):=by exact_mod_cast hp
  positivity

/-- Uniform threshold on every lifted ball, from the literal local
flat moment. A positive radius is chosen before the potential and
center. -/
theorem flatLift_newton_smallness {p:ℕ}(hp:0<p){C M:ℝ}(hC:0≤C)(hM:0≤M)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃R>0,∀(V:Euclidean 2→ℝ), Measurable V→(∀x,0≤V x)→
      flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      ∀(c:Euclidean (p+2))(r : ℝ), 0 < r → r ≤ R →
      IntegrableOn (fun y=>(‖c-y‖^p)⁻¹*V (projection y)) (ball c r) ∧
        (∫ y in ball c r,(‖c-y‖^p)⁻¹*V (projection y))≤euclideanNewtonSmallness p:=by
  let η:=euclideanNewtonSmallness p
  have hη:0<η:=euclideanNewtonSmallness_pos hp
  let D:ℝ:=(1+3)^(3:ℝ)*euclideanSurfaceMass 2
  have hD:0≤D:=by
    have H:=euclideanSurfaceMass_pos (n:=2) (by norm_num)
    dsimp[D];positivity
  let Φ:=fun r:ℝ=>C*M^(1/(3/2):ℝ)*(D*r^2)^(1/3:ℝ)
  have hΦ:Continuous Φ:=
    continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).rpow_const (fun _=>Or.inr (by norm_num)))
  have hΦ0:Φ 0=0:=by
    dsimp[Φ]
    rw [show (0:ℝ)^2=0 by norm_num,mul_zero,Real.zero_rpow (by norm_num : (1/3:ℝ)≠0),mul_zero]
  obtain ⟨δ,hδ,hδb⟩:=Metric.continuousAt_iff.mp hΦ.continuousAt η hη
  refine ⟨δ/2,by positivity,?_⟩
  intro V hVm hV0 hV c r hr hrR
  have hrδ:dist r (0:ℝ)<δ:=by rw [Real.dist_eq,sub_zero,abs_of_pos hr];linarith
  have Hη:=hδb hrδ
  rw [hΦ0,Real.dist_eq,sub_zero] at Hη
  have hΦr:Φ r≤η:=(le_abs_self _).trans Hη.le
  let f:=fun y=>ENNReal.ofReal (V y)
  have hf:Measurable f:=hVm.ennreal_ofReal
  have hpq:(3/2:ℝ).HolderConjugate 3:=by
    rw [Real.holderConjugate_iff]
    norm_num
  have H:= (hker c r f hf).1
  have Hb:=flatLogKernel_holder hpq hr hf (projection c)
  have hN:(∫⁻ y,f y^(3/2:ℝ))^(1/(3/2):ℝ)≤
      (ENNReal.ofReal M)^(1/(3/2):ℝ):=
    ENNReal.rpow_le_rpow hV (by norm_num)
  have Hupper:(∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^p)⁻¹)*f (projection y))≤ENNReal.ofReal (Φ r):=by
    calc
      _≤ENNReal.ofReal C * ((∫⁻ y,f y^(3/2:ℝ))^(1/(3/2):ℝ)*
        (ENNReal.ofReal (D*r^2))^(1/3:ℝ)):=H.trans (by gcongr)
      _≤ENNReal.ofReal C * ((ENNReal.ofReal M)^(1/(3/2):ℝ)*
        (ENNReal.ofReal (D*r^2))^(1/3:ℝ)):=by gcongr
      _=_:=by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD (sq_nonneg r)) (by norm_num),
          ←ENNReal.ofReal_mul (Real.rpow_nonneg hM _),
          ←ENNReal.ofReal_mul hC]
        unfold Φ
        congr 1
        ring
  let K:=fun y:Euclidean (p+2)=>(‖c-y‖^p)⁻¹*V (projection y)
  have hK0:∀y,0≤K y:=fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (hV0 _)
  have hKm:Measurable K:=((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv.mul
    (hVm.comp hproj)
  have hKint:(∫⁻ y in ball c r,ENNReal.ofReal (K y))≤ENNReal.ofReal η:=by
    have E(y:Euclidean (p+2)):ENNReal.ofReal (K y)=
        ENNReal.ofReal ((‖c-y‖^p)⁻¹)*f (projection y):=
      ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    simp_rw [E]
    exact Hupper.trans (ENNReal.ofReal_le_ofReal hΦr)
  have hKi:IntegrableOn K (ball c r):=
    ⟨hKm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hK0)).2
      (hKint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hKi,?_⟩
  have E:=ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hK0)
  rw [←E] at hKint
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 hKint

/-- Actual Harnack with radius controlled solely by the unweighted
local moment of a flat truncated potential. The smooth positive PDE
is retained as an explicit condition on the genuine lifted ball. -/
theorem flatLift_density_harnack {p:ℕ}(hp:0<p){C M:ℝ}(hC:0≤C)(hM:0≤M)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃R>0,∀ (V:Euclidean 2→ℝ),Measurable V→(∀x,0≤V x)→
      flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      ∀(c:Euclidean (p+2))(u:Euclidean (p+2)→ℝ),
      ContDiffOn ℝ ∞ u (ball c (4*R))→
      (∀x∈ball c (4*R),0<u x∧Δ u x=-(V (projection x)*u x))→
      ∀x∈closedBall c R,u c/euclideanNewtonHarnackConstant p≤u x∧
        u x≤euclideanNewtonHarnackConstant p*u c:=by
  obtain ⟨R,hR,H⟩:=flatLift_newton_smallness hp hC hM hproj hker
  refine ⟨R,hR,?_⟩
  intro V hVm hV0 hV c u hu hP
  exact positive_euclidean_newton_harnack hp hR c u (V∘projection) hu
    (fun x hx=>⟨(hP x hx).1,hV0 _, (hP x hx).2⟩)
    (fun x _ r hr hrR=>H V hVm hV0 hV x r hr hrR)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
