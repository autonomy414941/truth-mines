/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeProjectedFarKernels
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatKernelHolder
import Mathlib.Tactic

/-! # Near and far mass bounds for cut-off lifted sources

The near logarithmic / inverse kernels and the capped far kernels are
paired against actual flat moments. A fixed source measure may be the
restriction to any local ball. The auxiliary majorant is a genuine
nonnegative flat source (for a real source its literal norm suffices).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Ordinary near and far integrals, over a fixed restricted source measure. -/
def ProjectedPowerMass {n:ℕ}(ν:Measure (Euclidean n))(g:Euclidean n→ℝ)
    (p:ℕ)(α A:ℝ):Prop:=
  (∀ c r,0<r→
    IntegrableOn (fun y=>(‖c-y‖^p)⁻¹*g y) (ball c r) ν∧
    (∫ y in ball c r,(‖c-y‖^p)⁻¹*g y ∂ν)≤A*r^α) ∧
  (∀ c r,0<r→
    IntegrableOn (fun y=>(‖c-y‖^(p+1))⁻¹*g y) {y|r≤‖c-y‖} ν∧
    (∫ y in {y|r≤‖c-y‖},(‖c-y‖^(p+1))⁻¹*g y ∂ν)≤A*r^(α-1))

private theorem flat_holder_scale {p q C D N r b:ℝ}
    (hp:0<p)(hq:0<q)(hC:0≤C)(hD:0≤D)(hN:0≤N)(hr:0<r)
    {M:ℝ≥0∞}(hM:M≤ENNReal.ofReal N):
    ENNReal.ofReal C*(M^(1/p:ℝ)*(ENNReal.ofReal (D*r^b))^(1/q:ℝ))≤
      ENNReal.ofReal ((C*N^(1/p)*D^(1/q))*r^(b/q)):=by
  calc
    _≤ENNReal.ofReal C*((ENNReal.ofReal N)^(1/p:ℝ)*
      (ENNReal.ofReal (D*r^b))^(1/q:ℝ)):=by gcongr
    _=_:=by
      rw [ENNReal.ofReal_rpow_of_nonneg hN (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD (Real.rpow_nonneg hr.le _)) (by positivity),
        ←ENNReal.ofReal_mul (Real.rpow_nonneg hN _),←ENNReal.ofReal_mul hC]
      congr 1
      rw [Real.mul_rpow hD (Real.rpow_nonneg hr.le _),←Real.rpow_mul hr.le]
      rw [show b*(1/q)=b/q by ring]
      ring

private theorem ordinary_power_mass_of_extended {n:ℕ}{ν:Measure (Euclidean n)}
    (hν:ν≤volume) {g:Euclidean n→ℝ}(hg:Measurable g)(hg0:∀y,0≤g y)
    {projection:Euclidean n→Euclidean 2}{w:Euclidean n→ℝ≥0∞}
    {f:Euclidean 2→ℝ≥0∞}
    (hDom:∀ᵐ y ∂ν,ENNReal.ofReal (g y)≤w y*f (projection y))
    (c:Euclidean n)(S:Set (Euclidean n))(p:ℕ){A:ℝ}(hA:0≤A)
    (hMass:(∫⁻ y in S,w y*(ENNReal.ofReal ((‖c-y‖^p)⁻¹)*f (projection y)))≤ENNReal.ofReal A):
    IntegrableOn (fun y=>(‖c-y‖^p)⁻¹*g y) S ν ∧
      (∫ y in S,(‖c-y‖^p)⁻¹*g y ∂ν)≤A:=by
  let F:=fun y:Euclidean n=>(‖c-y‖^p)⁻¹*g y
  have hF:Measurable F:=((continuous_const.sub continuous_id).norm.measurable.pow_const _).inv.mul hg
  have hF0(y:Euclidean n):0≤F y:=mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (hg0 _)
  have H:(∫⁻ y in S,ENNReal.ofReal (F y) ∂ν)≤ENNReal.ofReal A:=by
    calc
      _≤∫⁻ y in S,w y*(ENNReal.ofReal ((‖c-y‖^p)⁻¹)*f (projection y)) ∂ν:=by
        apply lintegral_mono_ae
        filter_upwards [hDom.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
        unfold F
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
        calc
          _≤ENNReal.ofReal ((‖c-y‖^p)⁻¹)*(w y*f (projection y)):=by gcongr
          _=_:=by ac_rfl
      _≤∫⁻ y in S,w y*(ENNReal.ofReal ((‖c-y‖^p)⁻¹)*f (projection y)):=
        lintegral_mono' (Measure.restrict_mono Subset.rfl hν) le_rfl
      _≤_:=hMass
  have hI:IntegrableOn F S ν:=
    ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)).2
      (H.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hF0)] at H
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp H

/-- The logarithmic near kernel and capped inverse far kernel give
the two-thirds decay from an actual flat L^(3/2) moment. -/
theorem projected_log_source_power_mass {n p:ℕ}
    {projection:Euclidean n→Euclidean 2}{C D N:ℝ}(hC:0≤C)(hD:0≤D)(hN:0≤N)
    (hNear:HasFlatLiftKernelBounds projection p C)
    (hFar:HasProjectedWeightedKernelBounds projection (fun _=>1) p D):
    ∃A≥0,∀ (ν:Measure (Euclidean n)),ν≤volume→∀ (g:Euclidean n→ℝ),Measurable g→
    (∀y,0≤g y)→∀ (f:Euclidean 2→ℝ≥0∞),Measurable f→
    (∫⁻ y,f y^(3/2:ℝ))≤ENNReal.ofReal N→
    (∀ᵐ y ∂ν,ENNReal.ofReal (g y)≤f (projection y))→
    ProjectedPowerMass ν g p (2/3) A:=by
  let X:ℝ:=(1+3)^(3:ℝ)*euclideanSurfaceMass 2
  let Y:ℝ:=euclideanSurfaceMass 2*(1/2+1/((1:ℝ)*3-2))
  have hm:=euclideanSurfaceMass_pos (n:=2) (by norm_num)
  have hX:0≤X:=by dsimp[X];positivity
  have hY:0≤Y:=by dsimp[Y];positivity
  let A:=max (C*N^(1/(3/2:ℝ))*X^(1/3:ℝ)) (D*N^(1/(3/2:ℝ))*Y^(1/3:ℝ))
  have hA:0≤A:=(by positivity : 0≤C*N^(1/(3/2:ℝ))*X^(1/3:ℝ)).trans (le_max_left _ _)
  refine ⟨A,hA,?_⟩
  intro ν hν g hg hg0 f hf hM hDom
  have hdom:∀ᵐ y ∂ν,ENNReal.ofReal (g y)≤(fun _=>1:Euclidean n→ℝ≥0∞) y*f (projection y):=by
    simpa using hDom
  have hpq:(3/2:ℝ).HolderConjugate 3:=by rw [Real.holderConjugate_iff];norm_num
  constructor
  · intro c r hr
    apply ordinary_power_mass_of_extended hν hg hg0 hdom c (ball c r) p (by positivity)
    simp only [one_mul]
    apply ((hNear c r f hf).1.trans ?_)
    apply (mul_le_mul_right (flatLogKernel_holder hpq hr hf (projection c)) _).trans
    have H:=flat_holder_scale (p:=3/2) (q:=3) (b:=2) (by norm_num) (by norm_num) hC hX hN hr hM
    have E:(r:ℝ)^2=r^(2:ℝ):=by norm_num
    rw [←E] at H
    apply H.trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  · intro c r hr
    apply ordinary_power_mass_of_extended hν hg hg0 hdom c {y|r≤‖c-y‖} (p+1) (by positivity)
    apply (hFar.2 c r 1 hr (by norm_num) f hf).trans
    norm_num only [Nat.cast_one]
    apply (mul_le_mul_right (flatCappedKernel_holder (k:=1) hpq hr (by norm_num) hf (projection c)) _).trans
    have H:=flat_holder_scale (p:=3/2) (q:=3) (b:=-1) (by norm_num) (by norm_num) hD hY hN hr hM
    have E:euclideanSurfaceMass 2*r^(2-(1:ℝ)*3)*(1/2+1/(1*3-2))=Y*r^(-1:ℝ):=by
      dsimp[Y];norm_num;ring
    rw [E]
    apply H.trans
    apply ENNReal.ofReal_le_ofReal
    rw [show (-1:ℝ)/3=-(1/3:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)

/-- Both the genuine divergence potential and a source with one inverse
radial coordinate use one excess kernel degree. The actual flat L5
moment gives the three-fifths near decay and minus-two-fifths far decay. -/
theorem projected_inverse_source_power_mass {n m:ℕ}
    {projection:Euclidean n→Euclidean 2}{w:Euclidean n→ℝ≥0∞}{C N:ℝ}
    (hC:0≤C)(hN:0≤N)(hKer:HasProjectedWeightedKernelBounds projection w m C):
    ∃A≥0,∀ (ν:Measure (Euclidean n)),ν≤volume→∀ (g:Euclidean n→ℝ),Measurable g→
    (∀y,0≤g y)→∀ (f:Euclidean 2→ℝ≥0∞),Measurable f→
    (∫⁻ y,f y^(5:ℝ))≤ENNReal.ofReal N→
    (∀ᵐ y ∂ν,ENNReal.ofReal (g y)≤w y*f (projection y))→
    ProjectedPowerMass ν g (m+1) (3/5) A:=by
  let X:ℝ:=euclideanSurfaceMass 2/(2-(5/4:ℝ))
  let Y:ℝ:=euclideanSurfaceMass 2*(1/2+1/((2:ℝ)*(5/4)-2))
  have hm:=euclideanSurfaceMass_pos (n:=2) (by norm_num)
  have hX:0≤X:=by dsimp[X];positivity
  have hY:0≤Y:=by dsimp[Y];positivity
  let A:=max (C*N^(1/5:ℝ)*X^(1/(5/4:ℝ))) (C*N^(1/5:ℝ)*Y^(1/(5/4:ℝ)))
  have hA:0≤A:=(by positivity : 0≤C*N^(1/5:ℝ)*X^(1/(5/4:ℝ))).trans (le_max_left _ _)
  refine ⟨A,hA,?_⟩
  intro ν hν g hg hg0 f hf hM hDom
  have hpq:(5:ℝ).HolderConjugate (5/4):=by rw [Real.holderConjugate_iff];norm_num
  constructor
  · intro c r hr
    apply ordinary_power_mass_of_extended hν hg hg0 hDom c (ball c r) (m+1) (by positivity)
    apply (hKer.1 c r f hf).trans
    apply (mul_le_mul_right (flatInverseKernel_holder hpq (by norm_num) hr hf (projection c)) _).trans
    have H:=flat_holder_scale (p:=5) (q:=5/4) (b:=3/4) (by norm_num) (by norm_num) hC hX hN hr hM
    have E:euclideanSurfaceMass 2*(r^(2-(5/4:ℝ))/(2-(5/4:ℝ)))=X*r^(3/4:ℝ):=by
      dsimp[X];norm_num;ring
    rw [E]
    apply H.trans
    rw [show (3/4:ℝ)/(5/4:ℝ)=3/5 by norm_num]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  · intro c r hr
    apply ordinary_power_mass_of_extended hν hg hg0 hDom c {y|r≤‖c-y‖} (m+1+1) (by positivity)
    apply (hKer.2 c r 2 hr (by norm_num) f hf).trans
    norm_num only [Nat.cast_ofNat]
    apply (mul_le_mul_right (flatCappedKernel_holder (k:=2) hpq hr (by norm_num) hf (projection c)) _).trans
    have H:=flat_holder_scale (p:=5) (q:=5/4) (b:= -1/2) (by norm_num) (by norm_num) hC hY hN hr hM
    have E:euclideanSurfaceMass 2*r^(2-(2:ℝ)*(5/4))*(1/2+1/(2*(5/4)-2))=Y*r^(-1/2:ℝ):=by
      dsimp[Y];norm_num;ring
    rw [E]
    apply H.trans
    apply ENNReal.ofReal_le_ofReal
    rw [show (-1/2:ℝ)/(5/4:ℝ)=-(2/5:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
