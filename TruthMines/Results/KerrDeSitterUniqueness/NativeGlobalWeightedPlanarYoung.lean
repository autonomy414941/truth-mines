/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatKernelHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLiftedNewtonPotentialHolder
import Mathlib.Tactic

/-! # Ordinary planar moments for the corner gradient majorant

The global weighted source on a finite disk is in L^(7/5), not L^5.
The physical inverse-distance potential maps the former into L^4.
All moments are taken with ordinary planar Lebesgue measure, and the
single singular center is treated by the usual totalized reciprocal.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ENNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem real_power_moment_of_lintegral {f:Euclidean 2→ℝ}
    {ν:Measure (Euclidean 2)}{p C:ℝ}(hp:0<p)(hC:0≤C)
    (hm:AEStronglyMeasurable f ν)
    (h:(∫⁻ z,‖f z‖ₑ^p ∂ν)≤ENNReal.ofReal C):
    MemLp f (ENNReal.ofReal p) ν ∧ Integrable (fun z=>|f z|^p) ν ∧
      (∫ z,|f z|^p ∂ν)≤C:=by
  have hp0:(ENNReal.ofReal p)≠0:=(ENNReal.ofReal_pos.mpr hp).ne'
  have hLp:MemLp f (ENNReal.ofReal p) ν:=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top hm).2
      (by simpa only [ENNReal.toReal_ofReal hp.le] using h.trans_lt ENNReal.ofReal_lt_top)
  have hi:Integrable (fun z=>|f z|^p) ν:=by
    have I:=(integrable_norm_rpow_iff hm hp0 ENNReal.ofReal_ne_top).2 hLp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using I
  have E(z:Euclidean 2):‖f z‖ₑ^p=ENNReal.ofReal (|f z|^p):=by
    rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [E] at h
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg (f z)) p)] at h
  exact ⟨hLp,hi,(ENNReal.ofReal_le_ofReal_iff hC).1 h⟩

/-- The actual source, extended by zero outside the physical corner
disk. At the center the ordinary reciprocal is zero. -/
def flatCornerWeightedSource (R:ℝ)(h:Euclidean 2→ℝ):Euclidean 2→ℝ:=
  (ball (0:Euclidean 2) R).indicator (fun z=>h z/‖z‖)

/-- The exact Hölder exponents for h/|z| on a bounded corner disk. -/
theorem flat_inverse_weight_sevenFifths {R N:ℝ}(hR:0<R)(hN:0≤N)
    {h:Euclidean 2→ℝ}(hm:Measurable h)
    (hLp:MemLp h 5 (volume.restrict (ball 0 R)))
    (hh:(∫ z in ball 0 R,|h z|^(5:ℝ))≤N):
    let f:=flatCornerWeightedSource R h
    let A:=euclideanSurfaceMass 2*(R^(2-35/18:ℝ)/(2-35/18))
    MemLp f (ENNReal.ofReal (7/5:ℝ)) volume ∧
      Integrable (fun z=>|f z|^(7/5:ℝ)) ∧
      (∫ z,|f z|^(7/5:ℝ))≤N^(7/25:ℝ)*A^(18/25:ℝ):=by
  let h0:Euclidean 2→ℝ:=(ball 0 R).indicator h
  let K:=radialPower (n:=2) (Ioo 0 R) (-1)
  let A:=euclideanSurfaceMass 2*(R^(2-35/18:ℝ)/(2-35/18))
  let f:=flatCornerWeightedSource R h
  have h0m:Measurable h0:=hm.indicator measurableSet_ball
  have h0Lp:MemLp h0 (ENNReal.ofReal (5:ℝ)) volume:=by
    apply (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
    simpa using hLp
  have h0I:Integrable (fun z=>|h0 z|^(5:ℝ)):=by
    have H:=(integrable_norm_rpow_iff h0m.aestronglyMeasurable
      (by norm_num : ENNReal.ofReal (5:ℝ)≠0) ENNReal.ofReal_ne_top).2 h0Lp
    simpa [Real.norm_eq_abs] using H
  have h0E:(fun z=>|h0 z|^(5:ℝ))=(ball (0:Euclidean 2) R).indicator
      (fun z=>|h z|^(5:ℝ)):=by
    funext z
    by_cases hz:z∈ball (0:Euclidean 2) R <;> simp [h0,hz]
  have h0M:(∫⁻ z,(ENNReal.ofReal |h0 z|)^(5:ℝ))≤ENNReal.ofReal N:=by
    have E(z:Euclidean 2):(ENNReal.ofReal |h0 z|)^(5:ℝ)=
        ENNReal.ofReal (|h0 z|^(5:ℝ)):=ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)
    simp_rw [E]
    rw [←ofReal_integral_eq_lintegral_ofReal h0I
      (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg (h0 z)) _),
      h0E,integral_indicator measurableSet_ball]
    exact ENNReal.ofReal_le_ofReal hh
  have hKm:Measurable K:=radialPower_measurable measurableSet_Ioo (-1)
  have hK0(z:Euclidean 2):0≤K z:=radialPower_nonneg _ _ _
  have hKE:(∫⁻ z,(ENNReal.ofReal (K z))^(35/18:ℝ))=ENNReal.ofReal A:=
    flatInverseKernel_lintegral_moment (q:=35/18) (by norm_num) (by norm_num) hR
  have hA:0≤A:=by
    dsimp [A]
    have hs:=euclideanSurfaceMass_pos (n:=2) (by norm_num)
    positivity
  have hfEq(z:Euclidean 2):f z=h0 z*K z:=by
    by_cases hz:z∈ball (0:Euclidean 2) R
    · have hrz:‖z‖<R:=by simpa only [mem_ball,dist_zero_right] using hz
      by_cases hz0:z=0
      · simp [f,flatCornerWeightedSource,h0,K,radialPower,hz0]
      · have hn:0<‖z‖:=norm_pos_iff.mpr hz0
        simp [f,flatCornerWeightedSource,h0,K,radialPower,hz,
          show ‖z‖∈Ioo (0:ℝ) R from ⟨hn,hrz⟩,Real.rpow_neg (norm_nonneg _),div_eq_mul_inv]
    · simp [f,flatCornerWeightedSource,h0,hz]
  have fm:Measurable f:=by
    rw [show f=(fun z=>h0 z*K z) from funext hfEq]
    exact h0m.mul hKm
  let U(z:Euclidean 2):ℝ≥0∞:=(ENNReal.ofReal |h0 z|)^(7/5:ℝ)
  let V(z:Euclidean 2):ℝ≥0∞:=(ENNReal.ofReal (K z))^(7/5:ℝ)
  have hUm:Measurable U:=((show Measurable (fun z=>|h0 z|) by simpa only [Real.norm_eq_abs] using h0m.norm).ennreal_ofReal).pow_const _
  have hVm:Measurable V:=hKm.ennreal_ofReal.pow_const _
  have hc:(25/7:ℝ).HolderConjugate (25/18:ℝ):=⟨by norm_num,by norm_num,by norm_num⟩
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc hUm.aemeasurable hVm.aemeasurable
  have E(z:Euclidean 2):‖f z‖ₑ^(7/5:ℝ)=U z*V z:=by
    rw [hfEq,Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (hK0 z),
      ENNReal.ofReal_mul (abs_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have E1(z:Euclidean 2):U z^(25/7:ℝ)=(ENNReal.ofReal |h0 z|)^(5:ℝ):=by
    dsimp [U]
    rw [←ENNReal.rpow_mul,show (7/5:ℝ)*(25/7)=5 by norm_num]
  have E2(z:Euclidean 2):V z^(25/18:ℝ)=(ENNReal.ofReal (K z))^(35/18:ℝ):=by
    dsimp [V]
    rw [←ENNReal.rpow_mul,show (7/5:ℝ)*(25/18)=35/18 by norm_num]
  simp_rw [E1,E2] at H
  rw [hKE] at H
  have HB:(∫⁻ z,‖f z‖ₑ^(7/5:ℝ))≤ENNReal.ofReal (N^(7/25:ℝ)*A^(18/25:ℝ)):=by
    simp_rw [E]
    calc
      _≤_:=H
      _≤(ENNReal.ofReal N)^(7/25:ℝ)*(ENNReal.ofReal A)^(18/25:ℝ):=by
        norm_num only [one_div_div,div_one]
        gcongr
      _=_:=by rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN _),
        ←ENNReal.ofReal_rpow_of_nonneg hN (by norm_num),
        ←ENNReal.ofReal_rpow_of_nonneg hA (by norm_num)]
  exact real_power_moment_of_lintegral (by norm_num) (by positivity) fm.aestronglyMeasurable HB

/-- Ordinary scalar inverse-kernel Young inequality, including
integrability of the literal convolution fibers almost everywhere. -/
theorem flat_inverse_young_real {p q r R N:ℝ}
    (hp:1<p)(hq:1<q)(hq2:q<2)(hpr:p<r)(hqr:q<r)
    (hex:1/p+1/q=1+1/r)(hR:0<R)(hN:0≤N)
    {f:Euclidean 2→ℝ}(hf:FlatLpMomentBound f p N):
    let K:=radialPower (n:=2) (Ioo 0 R) (-1)
    let G:=fun x:Euclidean 2=>∫ y,K (x-y)*f y
    let A:=euclideanSurfaceMass 2*(R^(2-q)/(2-q))
    (∀ᵐ x ∂volume,Integrable (fun y=>K (x-y)*f y)) ∧
      MemLp G (ENNReal.ofReal r) volume ∧ Integrable (fun x=>|G x|^r) ∧
      (∫ x,|G x|^r)≤N^(r/p)*A^(r/q):=by
  let K:=radialPower (n:=2) (Ioo 0 R) (-1)
  let G(x:Euclidean 2):ℝ:=∫ y,K (x-y)*f y
  let A:=euclideanSurfaceMass 2*(R^(2-q)/(2-q))
  let H:=positiveEuclideanConvolution (fun y=>ENNReal.ofReal |f y|)
    (fun y=>ENNReal.ofReal (K y))
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hr:0<r:=by linarith
  have hA:0≤A:=by dsimp [A];have hs:=euclideanSurfaceMass_pos (n:=2) (by norm_num);positivity
  have hKm:Measurable K:=radialPower_measurable measurableSet_Ioo (-1)
  have hK0(z:Euclidean 2):0≤K z:=radialPower_nonneg _ _ _
  have hFm:Measurable (fun y=>ENNReal.ofReal |f y|):=(show Measurable (fun z=>|f z|) by simpa only [Real.norm_eq_abs] using hf.1.norm).ennreal_ofReal
  have hHm:Measurable H:=positiveEuclideanConvolution_measurable hFm hKm.ennreal_ofReal
  have hY:(∫⁻ x,H x^r)≤ENNReal.ofReal (N^(r/p)*A^(r/q)):=by
    refine (flatInverseKernel_young hp hq hq2 hpr hqr hex hR hFm).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN _),
      ←ENNReal.ofReal_rpow_of_nonneg hN (by positivity),
      ←ENNReal.ofReal_rpow_of_nonneg hA (by positivity)]
    gcongr
    exact hf.extended hp0
  have hHfin:∀ᵐ x ∂volume,H x<⊤:=by
    have he:=ae_lt_top (hHm.pow_const r) (hY.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [he] with x hx
    by_contra! h
    have htop:H x=⊤:=top_unique h
    change H x^r<⊤ at hx
    rw [htop,ENNReal.top_rpow_of_pos hr] at hx
    exact (lt_irrefl _) hx
  have hfiber(x:Euclidean 2):(∫⁻ y,‖K (x-y)*f y‖ₑ)=H x:=by
    unfold H positiveEuclideanConvolution
    apply lintegral_congr
    intro y
    rw [Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (hK0 _),
      ENNReal.ofReal_mul (hK0 _),mul_comm]
  have hfib:∀ᵐ x ∂volume,Integrable (fun y=>K (x-y)*f y):=by
    filter_upwards [hHfin] with x hx
    exact ⟨((hKm.comp (measurable_const.sub measurable_id)).mul hf.1).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (by rwa [hfiber])⟩
  have hGm:AEStronglyMeasurable G volume:=by
    have hprod:Measurable (fun z:Euclidean 2×Euclidean 2=>K (z.1-z.2)*f z.2):=
      (hKm.comp (measurable_fst.sub measurable_snd)).mul (hf.1.comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hpt(x:Euclidean 2):‖G x‖ₑ≤H x:=
    (enorm_integral_le_lintegral_enorm _).trans_eq (hfiber x)
  have hGp:(∫⁻ x,‖G x‖ₑ^r)≤ENNReal.ofReal (N^(r/p)*A^(r/q)):=
    (lintegral_mono fun x=>ENNReal.rpow_le_rpow (hpt x) hr.le).trans hY
  exact ⟨hfib,real_power_moment_of_lintegral hr (by positivity) hGm hGp⟩

/-- The ordinary inverse-distance integral on the actual disk,
with no artificial truncation of source-target pairs on that disk.
Its finite whole-space convolution estimate is transferred using
the cutoff of radius twice the disk radius. -/
theorem flat_ball_inverse_young_real {p q r R N:ℝ}
    (hp:1<p)(hq:1<q)(hq2:q<2)(hpr:p<r)(hqr:q<r)
    (hex:1/p+1/q=1+1/r)(hR:0<R)(hN:0≤N)
    {f:Euclidean 2→ℝ}(hf:Measurable f)
    (hLp:MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 R)))
    (hM:(∫ y in ball (0:Euclidean 2) R,|f y|^p)≤N):
    let D:=ball (0:Euclidean 2) R
    let G:=fun x:Euclidean 2=>∫ y in D,‖x-y‖⁻¹*f y
    let A:=euclideanSurfaceMass 2*((2*R)^(2-q)/(2-q))
    (∀ᵐ x ∂volume.restrict D,IntegrableOn (fun y=>‖x-y‖⁻¹*f y) D) ∧
      MemLp G (ENNReal.ofReal r) (volume.restrict D) ∧
      IntegrableOn (fun x=>|G x|^r) D ∧
      (∫ x in D,|G x|^r)≤N^(r/p)*A^(r/q):=by
  let D:=ball (0:Euclidean 2) R
  let f0:=D.indicator f
  let K:=radialPower (n:=2) (Ioo 0 (2*R)) (-1)
  let G0(x:Euclidean 2):ℝ:=∫ y,K (x-y)*f0 y
  let G(x:Euclidean 2):ℝ:=∫ y in D,‖x-y‖⁻¹*f y
  have hD:MeasurableSet D:=measurableSet_ball
  have hfp:FlatLpMomentBound f0 p N:=by
    refine ⟨hf.indicator hD,(memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hLp,?_⟩
    have E:(fun z=>|f0 z|^p)=D.indicator (fun z=>|f z|^p):=by
      funext z
      by_cases hz:z∈D <;> simp [f0,hz,show p≠0 by linarith]
    rw [E,integral_indicator hD]
    exact hM
  obtain ⟨hI,hG0,hG0I,hG0M⟩:=flat_inverse_young_real hp hq hq2 hpr hqr hex
    (by linarith : 0<2*R) hN hfp
  change MemLp G0 (ENNReal.ofReal r) volume at hG0
  change Integrable (fun x=>|G0 x|^r) at hG0I
  change (∫ x,|G0 x|^r)≤_ at hG0M
  have hKer(x:Euclidean 2)(hx:x∈D):
      (fun y=>K (x-y)*f0 y)=D.indicator (fun y=>‖x-y‖⁻¹*f y):=by
    funext y
    by_cases hy:y∈D
    · have hxR:‖x‖<R:=by simpa only [D,mem_ball,dist_zero_right] using hx
      have hyR:‖y‖<R:=by simpa only [D,mem_ball,dist_zero_right] using hy
      have hdist:‖x-y‖<2*R:=(norm_sub_le x y).trans_lt (by linarith)
      by_cases he:x-y=0
      · simp [K,radialPower,f0,hy,he]
      · simp [K,radialPower,f0,hy,show ‖x-y‖∈Ioo (0:ℝ) (2*R) from
          ⟨norm_pos_iff.mpr he,hdist⟩,Real.rpow_neg (norm_nonneg _)]
    · simp [f0,hy]
  have hG(x:Euclidean 2)(hx:x∈D):G0 x=G x:=by
    unfold G0 G
    rw [hKer x hx,integral_indicator hD]
  have hAE:G0=ᵐ[volume.restrict D] G:=(ae_restrict_mem hD).mono hG
  have hi:∀ᵐ x ∂volume.restrict D,IntegrableOn (fun y=>‖x-y‖⁻¹*f y) D:=by
    filter_upwards [ae_restrict_of_ae hI,ae_restrict_mem hD] with x hix hx
    apply (integrable_indicator_iff hD).1
    rwa [←hKer x hx]
  have hGi:IntegrableOn (fun x=>|G x|^r) D:=
    (hG0I.integrableOn (s:=D)).congr ((hAE.mono fun x hx=>by change |G0 x|^r=|G x|^r;rw [hx]))
  refine ⟨hi,(memLp_congr_ae hAE).1 (hG0.restrict D),hGi,?_⟩
  change (∫ x in D,|G x|^r)≤_
  rw [integral_congr_ae (hAE.symm.mono fun x hx=>by rw [hx])]
  exact (setIntegral_le_integral hG0I (Eventually.of_forall fun x=>Real.rpow_nonneg (abs_nonneg _) _)).trans hG0M

/-- The ordinary L4 inverse-potential estimate for the actual
weighted source on the whole finite corner disk. -/
theorem flat_ball_weighted_inverse_potential_four {R N:ℝ}(hR:0<R)(hN:0≤N)
    {h:Euclidean 2→ℝ}(hm:Measurable h)
    (hLp:MemLp h 5 (volume.restrict (ball 0 R)))
    (hM:(∫ y in ball (0:Euclidean 2) R,|h y|^(5:ℝ))≤N):
    let D:=ball (0:Euclidean 2) R
    let f:=fun y:Euclidean 2=>h y/‖y‖
    let G:=fun x:Euclidean 2=>∫ y in D,‖x-y‖⁻¹*f y
    let A:=euclideanSurfaceMass 2*(R^(2-35/18:ℝ)/(2-35/18))
    let B:=euclideanSurfaceMass 2*((2*R)^(2-28/15:ℝ)/(2-28/15))
    (∀ᵐ x ∂volume.restrict D,IntegrableOn (fun y=>‖x-y‖⁻¹*f y) D) ∧
      MemLp G 4 (volume.restrict D) ∧ IntegrableOn (fun x=>|G x|^(4:ℝ)) D ∧
      (∫ x in D,|G x|^(4:ℝ))≤(N^(7/25:ℝ)*A^(18/25:ℝ))^(4/(7/5):ℝ)*B^(4/(28/15):ℝ):=by
  let D:=ball (0:Euclidean 2) R
  let f:=fun y:Euclidean 2=>h y/‖y‖
  let A:=euclideanSurfaceMass 2*(R^(2-35/18:ℝ)/(2-35/18))
  have hA:0≤A:=by dsimp [A];positivity [euclideanSurfaceMass_pos (n:=2) (by norm_num)]
  have h0:=flat_inverse_weight_sevenFifths hR hN hm hLp hM
  have hf:MemLp f (ENNReal.ofReal (7/5:ℝ)) (volume.restrict D):=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).1 h0.1
  have E:(fun z=>|flatCornerWeightedSource R h z|^(7/5:ℝ))=
      D.indicator (fun z=>|f z|^(7/5:ℝ)):=by
    funext z
    by_cases hz:z∈D <;> simp [flatCornerWeightedSource,D,f,hz]
  have hF:(∫ y in D,|f y|^(7/5:ℝ))≤N^(7/25:ℝ)*A^(18/25:ℝ):=by
    rw [←integral_indicator measurableSet_ball,←E]
    exact h0.2.2
  have H:=flat_ball_inverse_young_real (p:=7/5) (q:=28/15) (r:=4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hR (by positivity : 0≤N^(7/25:ℝ)*A^(18/25:ℝ))
    (f:=f) (hm.div continuous_norm.measurable) hf hF
  simpa only [show ENNReal.ofReal (4:ℝ)=4 by norm_num] using H

/-- The real gradient majorant |z|^(-2/5) has finite fourth moment
on the actual disk, with the exact radial integral. -/
theorem flat_inverse_twoFifths_fourth_moment {R:ℝ}(hR:0<R):
    MemLp (fun z:Euclidean 2=>‖z‖^(-2/5:ℝ)) 4 (volume.restrict (ball 0 R)) ∧
    IntegrableOn (fun z:Euclidean 2=> (‖z‖^(-2/5:ℝ))^(4:ℝ)) (ball 0 R) ∧
    (∫ z:Euclidean 2 in ball 0 R,(‖z‖^(-2/5:ℝ))^(4:ℝ))=
      euclideanSurfaceMass 2*(R^(2/5:ℝ)/(2/5)):=by
  let f:=radialPower (n:=2) (Ioo 0 R) (-2/5)
  have H:=radialPower_inner (n:=2) (by norm_num) hR (b:=(-2/5:ℝ)*4) (by norm_num)
  have E:(fun z:Euclidean 2=>‖f z‖^(4:ℝ))=radialPower (Ioo 0 R) ((-2/5:ℝ)*4):=by
    funext z
    exact radialPower_norm_rpow _ _ _ (by norm_num) z
  have fm:Measurable f:=radialPower_measurable measurableSet_Ioo (-2/5)
  have fLp:MemLp f (ENNReal.ofReal (4:ℝ)) volume:=
    (integrable_norm_rpow_iff fm.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).1
      (by rw [ENNReal.toReal_ofReal (by norm_num : 0≤(4:ℝ)),E];exact H.1)
  have Ef:f=(ball (0:Euclidean 2) R).indicator (fun z=>‖z‖^(-2/5:ℝ)):=by
    funext z
    by_cases hz:z∈ball (0:Euclidean 2) R
    · have hrz:‖z‖<R:=by simpa only [mem_ball,dist_zero_right] using hz
      by_cases hz0:z=0
      · simp [f,radialPower,hz0,show (0:Euclidean 2)∈ball 0 R from mem_ball_self hR]
      · simp [f,radialPower,hz,show ‖z‖∈Ioo (0:ℝ) R from ⟨norm_pos_iff.mpr hz0,hrz⟩]
    · have hnot:‖z‖∉Ioo (0:ℝ) R:=fun h=>hz (by simpa only [mem_ball,dist_zero_right] using h.2)
      simp [f,radialPower,hz,hnot]
  have Ep:(fun z:Euclidean 2=>‖f z‖^(4:ℝ))=(ball (0:Euclidean 2) R).indicator
      (fun z=>(‖z‖^(-2/5:ℝ))^(4:ℝ)):=by
    funext z
    by_cases hz:z∈ball (0:Euclidean 2) R <;>
      simp [Ef,hz,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (-2/5))]
  rw [Ef] at fLp
  have hi:IntegrableOn (fun z:Euclidean 2=>(‖z‖^(-2/5:ℝ))^(4:ℝ)) (ball 0 R):=by
    apply (integrable_indicator_iff measurableSet_ball).1
    rw [←Ep,E]
    exact H.1
  refine ⟨(memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).1 (by simpa using fLp),hi,?_⟩
  rw [←integral_indicator measurableSet_ball,←Ep,E,H.2]
  norm_num

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
