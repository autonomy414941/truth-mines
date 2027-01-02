/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSmoothCompactNewtonPotential
import Mathlib.Tactic

/-! # Flat Newton majorants at actual finite points

The logarithmic kernel is bounded pointwise by Hölder from flat L3/2.
The inverse kernel has an L5 Young bound. A per-field finite bound
on the input (not a uniform estimate) ensures finite convolution
at every point, so the real representative does not lose infinite
values under ENNReal.toReal.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def flatNewtonLogConvolution (r:ℝ)(V:Euclidean 2→ℝ)(x:Euclidean 2):ℝ≥0∞:=
  positiveEuclideanConvolution (fun y=>ENNReal.ofReal (V y))
    (fun y=>ENNReal.ofReal (flatLogKernel r y)) x

def flatNewtonInverseConvolution (r:ℝ)(V:Euclidean 2→ℝ)(x:Euclidean 2):ℝ≥0∞:=
  positiveEuclideanConvolution (fun y=>ENNReal.ofReal (V y))
    (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) x

def flatNewtonInverseMajorant (r:ℝ)(V:Euclidean 2→ℝ)(x:Euclidean 2):ℝ:=
  (flatNewtonInverseConvolution r V x).toReal

theorem flatNewtonInverseConvolution_ne_top {r:ℝ}(hr:0<r)
    (V:Euclidean 2→ℝ)(_hV:Measurable V)(hVb:∃B≥0,∀x,V x≤B)(x:Euclidean 2):
    flatNewtonInverseConvolution r V x≠⊤:=by
  obtain ⟨B,hB,hVB⟩:=hVb
  let k:=fun y:Euclidean 2=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)
  have hk:Measurable k:=(radialPower_measurable measurableSet_Ioo (-1)).ennreal_ofReal
  have hkm:(∫⁻ y,k (x-y))=ENNReal.ofReal (euclideanSurfaceMass 2*r):=by
    rw [((volume:Measure (Euclidean 2)).measurePreserving_sub_left x).lintegral_comp hk]
    have H:=flatInverseKernel_lintegral_moment (q:=1) (by norm_num) (by norm_num) hr
    norm_num at H
    simpa [k] using H
  have H:flatNewtonInverseConvolution r V x≤ENNReal.ofReal B*ENNReal.ofReal (euclideanSurfaceMass 2*r):=by
    unfold flatNewtonInverseConvolution positiveEuclideanConvolution
    have hk':Measurable (fun y:Euclidean 2=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
    rw [←hkm,←lintegral_const_mul _ hk']
    apply lintegral_mono
    intro y
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hVB y)) bot_le
  exact ne_of_lt (H.trans_lt (by finiteness))

theorem flatNewton_majorants {r M:ℝ}(hr:0<r)(hM:0≤M):
    ∃A≥0,∃N≥0,∀(V:Euclidean 2→ℝ),Measurable V→(∀x,0≤V x)→
      (∃B≥0,∀x,V x≤B)→flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      (∀x,flatNewtonLogConvolution r V x≤ENNReal.ofReal A) ∧
      Measurable (flatNewtonInverseMajorant r V) ∧
      (∀x,0≤flatNewtonInverseMajorant r V x) ∧
      (∀x,flatNewtonInverseConvolution r V x=ENNReal.ofReal (flatNewtonInverseMajorant r V x)) ∧
      flatPotentialMomentFive (flatNewtonInverseMajorant r V)≤ENNReal.ofReal N:=by
  let P:ℝ:=(1+3)^(3:ℝ)*euclideanSurfaceMass 2*r^2
  have hs:0<euclideanSurfaceMass 2:=euclideanSurfaceMass_pos (by norm_num)
  have hP:0≤P:=by dsimp[P];positivity
  let A:=M^(1/(3/2):ℝ)*P^(1/3:ℝ)
  let E:ℝ≥0∞:=(ENNReal.ofReal M)^(5/(3/2):ℝ)*
    (ENNReal.ofReal (euclideanSurfaceMass 2*(r^(2-15/8:ℝ)/(2-15/8))))^(5/(15/8):ℝ)
  have hE:E≠⊤:=by dsimp[E];finiteness
  have hA:0≤A:=by dsimp[A];positivity
  refine ⟨A,hA,E.toReal,ENNReal.toReal_nonneg,?_⟩
  intro V hV hV0 hVB hM0
  let f:=fun y=>ENNReal.ofReal (V y)
  have hf:Measurable f:=hV.ennreal_ofReal
  have hpq:(3/2:ℝ).HolderConjugate 3:=by rw [Real.holderConjugate_iff];norm_num
  have hlog(x:Euclidean 2):flatNewtonLogConvolution r V x≤ENNReal.ofReal A:=by
    have H:=flatLogKernel_holder hpq hr hf x
    calc
      _≤(∫⁻ y,f y^(3/2:ℝ))^(1/(3/2):ℝ)*(ENNReal.ofReal P)^(1/3:ℝ):=H
      _≤(ENNReal.ofReal M)^(1/(3/2):ℝ)*(ENNReal.ofReal P)^(1/3:ℝ):=by gcongr;exact hM0
      _=_:=by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num),ENNReal.ofReal_rpow_of_nonneg hP (by norm_num),
          ←ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
  let k:=fun y:Euclidean 2=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)
  have hk:Measurable k:=(radialPower_measurable measurableSet_Ioo (-1)).ennreal_ofReal
  have hQm:Measurable (flatNewtonInverseConvolution r V):=positiveEuclideanConvolution_measurable hf hk
  have he:∀x,flatNewtonInverseConvolution r V x=ENNReal.ofReal (flatNewtonInverseMajorant r V x):=
    fun x=>(ENNReal.ofReal_toReal (flatNewtonInverseConvolution_ne_top hr V hV hVB x)).symm
  refine ⟨hlog,ENNReal.measurable_toReal.comp hQm,fun _=>ENNReal.toReal_nonneg,he,?_⟩
  have H:=flatInverseKernel_young_threeHalves_to_five hr hf
  unfold flatPotentialMomentFive
  simp_rw [←he]
  rw [ENNReal.ofReal_toReal hE]
  exact H.trans (by dsimp[E];gcongr;exact hM0)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
