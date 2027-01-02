/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalLogGradientMoment
import Mathlib.Tactic

/-! # Normalized radial source comparison at an actual meridional point

The smooth density is divided by a positive constant. Its radial
quotients are bounded off the radial axis by the true logarithmic
gradient divided by the literal positive radius. No quotient value
is assigned at the radial axis by this estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem normalized_meridional_source_comparison {n:ℕ}{i:Fin 2}
    {q:Euclidean n→ℝ}{qflat:Euclidean 2→ℝ}
    (hq:ContDiff ℝ ∞ q)(hqflat:ContDiff ℝ ∞ qflat)
    {l b Hplus Hminus V F:ℝ}(hl:0<l)(hV:0≤V)
    (x:Euclidean n)(y:Euclidean 2)
    (hpos:0<qflat y)(hval:q x=qflat y)
    (hqB:l*q x≤b)
    (hnorm:‖fderiv ℝ q x‖=‖fderiv ℝ qflat y‖)
    (hF:F=‖fderiv ℝ (fun z=>Real.log (qflat z)) y‖)
    (hhp:y i*Hplus=partialDeriv i qflat y)
    (hhm:y i*Hminus=partialDeriv i qflat y):
    ‖gradient (fun z=>l*q z) x‖≤b*F∧
      (0<y i→(l*q x)*V/2+l*(|Hplus|+|Hminus|)≤b*V+2*b*(y i)⁻¹*F):=by
  have hF0:0≤F:=by rw [hF];exact norm_nonneg _
  have hb:0≤b:= (mul_nonneg hl.le (hval.symm ▸ hpos.le)).trans hqB
  have hNorm:l*‖fderiv ℝ qflat y‖≤b*F:=by
    rw [hF,euclidean_logGradient_norm hqflat y hpos]
    calc
      _=(l*qflat y)*(‖fderiv ℝ qflat y‖/qflat y):=by rw [mul_assoc,mul_div_cancel₀ _ hpos.ne']
      _≤b*(‖fderiv ℝ qflat y‖/qflat y):=mul_le_mul_of_nonneg_right
        (hval ▸ hqB) (div_nonneg (norm_nonneg _) hpos.le)
  refine ⟨?_,?_⟩
  · rw [euclidean_normalizedGradient_norm hq hl.le,hnorm]
    exact hNorm
  intro hi
  have hpart:|partialDeriv i qflat y|≤‖fderiv ℝ qflat y‖:=by
    rw [←Real.norm_eq_abs,partialDeriv]
    exact ((fderiv ℝ qflat y).le_opNorm (stdBasis i)).trans_eq (by rw [norm_stdBasis,mul_one])
  have hquotp:|Hplus|≤(y i)⁻¹*‖fderiv ℝ qflat y‖:=by
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hi).2
    rw [mul_comm,←abs_of_pos hi,←abs_mul,hhp]
    exact hpart
  have hquotm:|Hminus|≤(y i)⁻¹*‖fderiv ℝ qflat y‖:=by
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hi).2
    rw [mul_comm,←abs_of_pos hi,←abs_mul,hhm]
    exact hpart
  have Hp:l*|Hplus|≤(y i)⁻¹*(b*F):=by
    calc
      _≤l*((y i)⁻¹*‖fderiv ℝ qflat y‖):=mul_le_mul_of_nonneg_left hquotp hl.le
      _=(y i)⁻¹*(l*‖fderiv ℝ qflat y‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hi.le)
  have Hm:l*|Hminus|≤(y i)⁻¹*(b*F):=by
    calc
      _≤l*((y i)⁻¹*‖fderiv ℝ qflat y‖):=mul_le_mul_of_nonneg_left hquotm hl.le
      _=(y i)⁻¹*(l*‖fderiv ℝ qflat y‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hi.le)
  have HV:(l*q x)*V/2≤b*V/2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqB hV) (by norm_num)
  have hV2:b*V/2≤b*V:=by nlinarith [mul_nonneg hb hV]
  rw [mul_add]
  linarith only [Hp,Hm,HV,hV2]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
