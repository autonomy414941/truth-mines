/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGlobalWeightedPlanarYoung
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatNewtonMajorants
import Mathlib.Tactic

/-! # Ordinary L4 endpoint of the corner gradient majorant

This consumes the pointwise estimate of Theorem F, without proving
it here. The unweighted L3/2 to L5 inverse potential and the genuine
L7/5 to L4 weighted inverse potential are combined on a finite
planar disk. The finite-fiber assertion precedes use of the real
representative of the extended inverse convolution. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ENNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem fourth_le_one_abs_five (x:ℝ):x^4≤1+|x|^(5:ℝ):=by
  rw [show x^4=|x|^4 by
    calc x^4=(x^2)^2:=by ring
      _=(|x|^2)^2:=by rw [sq_abs]
      _=|x|^4:=by ring]
  rw [show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
  by_cases hx:|x|≤1
  · have H:|x|^4≤1:=by simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 4
    linarith [pow_nonneg (abs_nonneg x) 5]
  · have H:|x|^4≤|x|^5:=pow_le_pow_right₀ (le_of_not_ge hx) (by norm_num)
    linarith

/-- Finite-domain L5 to L4 consequence of the actual planar
three-halves inverse-potential theorem. -/
theorem flat_ball_inverse_threeHalves_fourth {R N:ℝ}(hR:0<R)(hN:0≤N)
    {f:Euclidean 2→ℝ}(hf:Measurable f)
    (hLp:MemLp f (ENNReal.ofReal (3/2:ℝ)) (volume.restrict (ball 0 R)))
    (hM:(∫ y in ball (0:Euclidean 2) R,|f y|^(3/2:ℝ))≤N):
    let B:=ball (0:Euclidean 2) R
    let G:=fun x:Euclidean 2=>∫ y in B,‖x-y‖⁻¹*f y
    let A:=euclideanSurfaceMass 2*((2*R)^(2-15/8:ℝ)/(2-15/8))
    (∀ᵐ x ∂volume.restrict B,IntegrableOn (fun y=>‖x-y‖⁻¹*f y) B)∧
    IntegrableOn (fun x=>G x^4) B∧
    (∫ x in B,G x^4)≤volume.real B+N^(5/(3/2):ℝ)*A^(5/(15/8):ℝ):=by
  let B:=ball (0:Euclidean 2) R
  let G:=fun x:Euclidean 2=>∫ y in B,‖x-y‖⁻¹*f y
  obtain ⟨hfib,hG,hGi,hGM⟩:=flat_ball_inverse_young_real (p:=3/2) (q:=15/8) (r:=5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hR hN hf hLp hM
  change MemLp G (ENNReal.ofReal (5:ℝ)) (volume.restrict B) at hG
  change IntegrableOn (fun x=>|G x|^(5:ℝ)) B at hGi
  have hconst:IntegrableOn (fun _:Euclidean 2=>(1:ℝ)) B:=integrableOn_const measure_ball_lt_top.ne
  have hsum:IntegrableOn (fun x=>1+|G x|^(5:ℝ)) B:=hconst.add hGi
  have hdom:∀ᵐ x ∂volume.restrict B,‖G x^4‖≤1+|G x|^(5:ℝ):=
    Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact fourth_le_one_abs_five _)
  have hI:IntegrableOn (fun x=>G x^4) B:=hsum.mono' (hG.aestronglyMeasurable.pow 4) hdom
  refine ⟨hfib,hI,?_⟩
  calc
    _≤∫ x in B,1+|G x|^(5:ℝ):=integral_mono_ae hI hsum
      (Eventually.of_forall fun x=>fourth_le_one_abs_five _)
    _≤_:=by
      rw [integral_add hconst hGi,setIntegral_const,smul_eq_mul,mul_one]
      exact add_le_add le_rfl hGM

/-- Actual equality of the raw cutoff convolution and its ordinary
fiber integral on the ball, whenever the latter is integrable.
In particular the extended convolution is not infinite. -/
theorem flatNewtonInverseConvolution_disk_fiber {R:ℝ}{f:Euclidean 2→ℝ}
    (hf:∀x,0≤f x){x:Euclidean 2}(hx:x∈ball 0 R)
    (hi:IntegrableOn (fun y=>‖x-y‖⁻¹*f y) (ball 0 R)):
    let B:=ball (0:Euclidean 2) R
    let K:=radialPower (n:=2) (Ioo 0 (2*R)) (-1)
    Integrable (fun y=>K (x-y)*B.indicator f y)∧
      flatNewtonInverseConvolution (2*R) (B.indicator f) x≠⊤∧
      (flatNewtonInverseConvolution (2*R) (B.indicator f) x).toReal=
        ∫ y in B,‖x-y‖⁻¹*f y:=by
  let B:=ball (0:Euclidean 2) R
  let K:=radialPower (n:=2) (Ioo 0 (2*R)) (-1)
  have e:(fun y=>K (x-y)*B.indicator f y)=B.indicator (fun y=>‖x-y‖⁻¹*f y):=by
    funext y
    by_cases hy:y∈B
    · have hxR:‖x‖<R:=by simpa only [mem_ball,dist_zero_right] using hx
      have hyR:‖y‖<R:=by simpa only [B,mem_ball,dist_zero_right] using hy
      have hxy:‖x-y‖<2*R:=(norm_sub_le x y).trans_lt (by linarith)
      by_cases hz:x-y=0
      · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
        simp [K,radialPower,hz]
      · simp [K,hy,show ‖x-y‖∈Ioo (0:ℝ) (2*R) from ⟨norm_pos_iff.mpr hz,hxy⟩,
          radialPower,Real.rpow_neg (norm_nonneg _)]
    · simp [hy]
  have hI:Integrable (fun y=>K (x-y)*B.indicator f y):=by
    rw [e,integrable_indicator_iff measurableSet_ball]
    exact hi
  have h0(y:Euclidean 2):0≤B.indicator f y:=indicator_nonneg (fun y _=>hf y) y
  have hK(y:Euclidean 2):0≤K y:=radialPower_nonneg _ _ _
  have H:flatNewtonInverseConvolution (2*R) (B.indicator f) x=
      ENNReal.ofReal (∫ y in B,‖x-y‖⁻¹*f y):=by
    unfold flatNewtonInverseConvolution positiveEuclideanConvolution
    change (∫⁻ y,ENNReal.ofReal (B.indicator f y)*ENNReal.ofReal (K (x-y)))=_
    simp_rw [←ENNReal.ofReal_mul (h0 _),mul_comm (B.indicator f _) _]
    rw [←ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun y=>mul_nonneg (hK _) (h0 y)),e,integral_indicator measurableSet_ball]
  change _∧_
  refine ⟨hI,by rw [H];exact ENNReal.ofReal_ne_top,?_⟩
  rw [H,ENNReal.toReal_ofReal]
  exact integral_nonneg (fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hf y))

private theorem pair_fourth_le {a b:ℝ}(ha:0≤a)(hb:0≤b):
    (a+b)^4≤16*(a^4+b^4):=by
  rcases le_total a b with h|h
  · have H:=pow_le_pow_left₀ (add_nonneg ha hb) (show a+b≤2*b by linarith) 4
    nlinarith [pow_nonneg ha 4]
  · have H:=pow_le_pow_left₀ (add_nonneg ha hb) (show a+b≤2*a by linarith) 4
    nlinarith [pow_nonneg hb 4]

private theorem four_add_fourth_le {a b c d:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(hd:0≤d):
    (a+b+c+d)^4≤256*(a^4+b^4+c^4+d^4):=by
  have H:=pair_fourth_le (add_nonneg ha hb) (add_nonneg hc hd)
  rw [show a+b+(c+d)=a+b+c+d by ring] at H
  nlinarith [pair_fourth_le ha hb,pair_fourth_le hc hd]

/-- True ordinary L4 integrability of the corner majorant.
The pointwise inequality is an explicit premise, not an inferred
physical equation. All constants precede every admitted field.
The full common source is genuinely a finite fiber almost
everywhere, despite its possible unboundedness at the center. -/
theorem corner_gradient_fourth_from_inverse_majorant {R M N B L b:ℝ}
    (hR:0<R)(hM:0≤M)(hN:0≤N)(hB:0≤B)(hL:0≤L)(hb:0≤b):
    ∃C≥0,∀(Vp h d:Euclidean 2→ℝ)(K:Set (Euclidean 2)),
      Measurable Vp→Measurable h→Measurable d→
      (∀z,0≤Vp z)→(∀z,0≤h z)→(∀z,0≤d z)→MeasurableSet K→K⊆ball 0 R→
      MemLp Vp (ENNReal.ofReal (3/2:ℝ)) (volume.restrict (ball 0 R))→
      MemLp h 5 (volume.restrict (ball 0 R))→
      (∫z in ball 0 R,|Vp z|^(3/2:ℝ))≤M→(∫z in ball 0 R,|h z|^(5:ℝ))≤N→
      let D:=ball (0:Euclidean 2) R
      let W:=D.indicator (fun z=>Vp z+B+B*(h z/‖z‖))
      let I:=flatNewtonInverseConvolution (2*R) W
      (∀ᵐ z ∂volume.restrict K,d z≤L*‖z‖^(-2/5:ℝ)+b*(I z).toReal)→
      (∀ᵐ z ∂volume.restrict D,
        Integrable (fun y=>radialPower (n:=2) (Ioo 0 (2*R)) (-1) (z-y)*W y)∧I z≠⊤)∧
      IntegrableOn (fun z=>d z^4) K∧(∫z in K,d z^4)≤C:=by
  let D:=ball (0:Euclidean 2) R
  let A5:=euclideanSurfaceMass 2*((2*R)^(2-15/8:ℝ)/(2-15/8))
  let A4:=euclideanSurfaceMass 2*(R^(2-35/18:ℝ)/(2-35/18))
  let B4:=euclideanSurfaceMass 2*((2*R)^(2-28/15:ℝ)/(2-28/15))
  let H0:=euclideanSurfaceMass 2*(R^(2/5:ℝ)/(2/5))
  let H1:=volume.real D+M^(5/(3/2):ℝ)*A5^(5/(15/8):ℝ)
  let H2:=volume.real D+(volume.real D)^(5/(3/2):ℝ)*A5^(5/(15/8):ℝ)
  let H3:=(N^(7/25:ℝ)*A4^(18/25:ℝ))^(4/(7/5):ℝ)*B4^(4/(28/15):ℝ)
  let C:=256*(L^4*H0+b^4*H1+(b*B)^4*H2+(b*B)^4*H3)
  have hs:=euclideanSurfaceMass_pos (n:=2) (by norm_num)
  have hvol:0≤volume.real D:=ENNReal.toReal_nonneg
  have hC:0≤C:=by dsimp [C,H0,H1,H2,H3,A5,A4,B4];positivity
  refine ⟨C,hC,?_⟩
  intro Vp h d K hv hh hd hv0 hh0 hd0 hK hKD hvLp hhLp hvM hhM
  let F:=fun z:Euclidean 2=>Vp z+B+B*(h z/‖z‖)
  let W:=D.indicator F
  let I:=flatNewtonInverseConvolution (2*R) W
  let Gv:=fun x:Euclidean 2=>∫ y in D,‖x-y‖⁻¹*Vp y
  let Gc:=fun x:Euclidean 2=>∫ y in D,‖x-y‖⁻¹*(1:ℝ)
  let Gh:=fun x:Euclidean 2=>∫ y in D,‖x-y‖⁻¹*(h y/‖y‖)
  change (∀ᵐ z ∂volume.restrict K,d z≤L*‖z‖^(-2/5:ℝ)+b*(I z).toReal)→
    (∀ᵐ z ∂volume.restrict D,
      Integrable (fun y=>radialPower (n:=2) (Ioo 0 (2*R)) (-1) (z-y)*W y)∧I z≠⊤)∧
    IntegrableOn (fun z=>d z^4) K∧(∫z in K,d z^4)≤C
  intro hbound
  haveI : IsFiniteMeasure (volume.restrict D):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hcLp:MemLp (fun _:Euclidean 2=>(1:ℝ)) (ENNReal.ofReal (3/2:ℝ)) (volume.restrict D):=memLp_const _
  have hcM:(∫ y in D,|(1:ℝ)|^(3/2:ℝ))≤volume.real D:=by simp
  obtain ⟨hvf,hvi,hvM4⟩:=flat_ball_inverse_threeHalves_fourth hR hM hv hvLp hvM
  obtain ⟨hcf,hci,hcM4⟩:=flat_ball_inverse_threeHalves_fourth hR hvol measurable_const hcLp hcM
  obtain ⟨hhf,_,hhi,hhM4⟩:=flat_ball_weighted_inverse_potential_four hR hN hh hhLp hhM
  change IntegrableOn (fun x=>Gv x^4) D at hvi
  change (∫ x in D,Gv x^4)≤H1 at hvM4
  change IntegrableOn (fun x=>Gc x^4) D at hci
  change (∫ x in D,Gc x^4)≤H2 at hcM4
  change IntegrableOn (fun x=>|Gh x|^(4:ℝ)) D at hhi
  change (∫ x in D,|Gh x|^(4:ℝ))≤H3 at hhM4
  have Gh0(x:Euclidean 2):0≤Gh x:=integral_nonneg fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (div_nonneg (hh0 y) (norm_nonneg _))
  have Gv0(x:Euclidean 2):0≤Gv x:=integral_nonneg fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hv0 y)
  have Gc0(x:Euclidean 2):0≤Gc x:=integral_nonneg fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
  have HE(x:Euclidean 2):|Gh x|^(4:ℝ)=Gh x^4:=by
    rw [abs_of_nonneg (Gh0 x),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  simp_rw [HE] at hhi hhM4
  have hF0(z:Euclidean 2):0≤F z:=add_nonneg (add_nonneg (hv0 z) hB)
    (mul_nonneg hB (div_nonneg (hh0 z) (norm_nonneg _)))
  have hFiber:∀ᵐ x ∂volume.restrict D,
      Integrable (fun y=>radialPower (n:=2) (Ioo 0 (2*R)) (-1) (x-y)*W y)∧
        I x≠⊤∧(I x).toReal=Gv x+B*Gc x+B*Gh x:=by
    filter_upwards [hvf,hcf,hhf,ae_restrict_mem measurableSet_ball] with x hxv hxc hxh hx
    have E:(fun y=>‖x-y‖⁻¹*F y)=
        (fun y=>(‖x-y‖⁻¹*Vp y+B*(‖x-y‖⁻¹*(1:ℝ)))+B*(‖x-y‖⁻¹*(h y/‖y‖))) :=by
      funext y
      dsimp [F]
      ring
    have hI:IntegrableOn (fun y=>‖x-y‖⁻¹*F y) D:=by
      rw [E]
      exact (hxv.add (hxc.const_mul B)).add (hxh.const_mul B)
    obtain ⟨hf,hn,he⟩:=flatNewtonInverseConvolution_disk_fiber hF0 hx hI
    refine ⟨hf,hn,?_⟩
    change (I x).toReal=_
    rw [he,E]
    calc
      _=(∫ y in D,‖x-y‖⁻¹*Vp y+B*(‖x-y‖⁻¹*(1:ℝ)))+
          (∫ y in D,B*(‖x-y‖⁻¹*(h y/‖y‖))) :=
        integral_add (hxv.add (hxc.const_mul B)) (hxh.const_mul B)
      _=Gv x+B*Gc x+B*Gh x:=by
        have HA: (∫ y in D,‖x-y‖⁻¹*Vp y+B*(‖x-y‖⁻¹*(1:ℝ)))=
            Gv x+(∫y in D,B*(‖x-y‖⁻¹*(1:ℝ))) :=
          integral_add hxv (hxc.const_mul B)
        rw [HA,integral_const_mul,integral_const_mul]
  refine ⟨hFiber.mono (fun x hx=>⟨hx.1,hx.2.1⟩),?_⟩
  obtain ⟨_,hRi,hRM⟩:=flat_inverse_twoFifths_fourth_moment hR
  let Rad:=fun z:Euclidean 2=>‖z‖^(-2/5:ℝ)
  have HR(z:Euclidean 2):(‖z‖^(-2/5:ℝ))^(4:ℝ)=Rad z^4:=by
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  simp_rw [HR] at hRi hRM
  change (∫z in D,Rad z^4)=H0 at hRM
  let U:=fun z=>(L^4*Rad z^4+b^4*Gv z^4+(b*B)^4*Gc z^4+(b*B)^4*Gh z^4)*256
  have hUi:IntegrableOn U D:=
    ((((hRi.const_mul (L^4)).add (hvi.const_mul (b^4))).add
      (hci.const_mul ((b*B)^4))).add (hhi.const_mul ((b*B)^4))).mul_const _
  have hU0(z:Euclidean 2):0≤U z:=by dsimp [U];positivity
  have hDom:∀ᵐ z ∂volume.restrict K,d z^4≤U z:=by
    filter_upwards [hbound,ae_mono (Measure.restrict_mono hKD le_rfl) hFiber] with z hz hzI
    change d z≤L*Rad z+b*(I z).toReal at hz
    rw [hzI.2.2] at hz
    have H0:0≤Rad z:=Real.rpow_nonneg (norm_nonneg _) _
    have hD:d z≤L*Rad z+b*Gv z+(b*B)*Gc z+(b*B)*Gh z:=by
      have E:b*(Gv z+B*Gc z+B*Gh z)=b*Gv z+(b*B)*Gc z+(b*B)*Gh z:=by ring
      rw [E] at hz
      linarith only [hz]
    have H:=pow_le_pow_left₀ (hd0 z) hD 4
    have H4:=four_add_fourth_le (mul_nonneg hL H0) (mul_nonneg hb (Gv0 z))
      (mul_nonneg (mul_nonneg hb hB) (Gc0 z)) (mul_nonneg (mul_nonneg hb hB) (Gh0 z))
    exact H.trans (H4.trans_eq (by dsimp [U];ring))
  have hUiK:=hUi.mono_set hKD
  have hdi:IntegrableOn (fun z=>d z^4) K:=hUiK.mono' (hd.pow_const 4).aestronglyMeasurable
    (hDom.mono fun z hz=>by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])
  refine ⟨hdi,?_⟩
  calc
    _≤∫ z in K,U z:=integral_mono_ae hdi hUiK hDom
    _≤∫ z in D,U z:=setIntegral_mono_set hUi (Eventually.of_forall hU0)
      hKD.eventuallySubset
    _≤C:=by
      let U0:=fun z=>L^4*Rad z^4
      let U1:=fun z=>b^4*Gv z^4
      let U2:=fun z=>(b*B)^4*Gc z^4
      let U3:=fun z=>(b*B)^4*Gh z^4
      have I0:IntegrableOn U0 D:=hRi.const_mul _
      have I1:IntegrableOn U1 D:=hvi.const_mul _
      have I2:IntegrableOn U2 D:=hci.const_mul _
      have I3:IntegrableOn U3 D:=hhi.const_mul _
      have E:(∫ z in D,U z)=
          ((∫z in D,U0 z)+(∫z in D,U1 z)+(∫z in D,U2 z)+(∫z in D,U3 z))*256:=by
        change (∫ z in D,((U0+U1+U2+U3) z)*256)=_
        rw [integral_mul_const]
        have E0:(∫z in D,(U0+U1+U2+U3) z)=
            (∫z in D,(U0+U1+U2) z)+(∫z in D,U3 z):=
          integral_add ((I0.add I1).add I2) I3
        have E1:(∫z in D,(U0+U1+U2) z)=(∫z in D,(U0+U1) z)+(∫z in D,U2 z):=
          integral_add (I0.add I1) I2
        have E2:(∫z in D,(U0+U1) z)=(∫z in D,U0 z)+(∫z in D,U1 z):=
          integral_add I0 I1
        rw [E0,E1,E2]
      rw [E]
      dsimp [U0,U1,U2,U3,C]
      simp_rw [integral_const_mul]
      have H:=add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hRM.le (pow_nonneg hL 4))
        (mul_le_mul_of_nonneg_left hvM4 (pow_nonneg hb 4)))
        (mul_le_mul_of_nonneg_left hcM4 (pow_nonneg (mul_nonneg hb hB) 4)))
        (mul_le_mul_of_nonneg_left hhM4 (pow_nonneg (mul_nonneg hb hB) 4))
      linarith only [H]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
