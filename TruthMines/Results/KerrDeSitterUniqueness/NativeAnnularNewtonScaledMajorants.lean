/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitCutoffNewtonSplit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEndpointYoungAnnular
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftDensityGradientL5
import Mathlib.Tactic

/-! # Radius-dependent flat Newton majorants on the annular split

A three-halves source and a five-moment source multiplied by
a reciprocal fixed annular radius contribute different powers
to the local logarithmic convolution. The genuine inverse
kernel has mass proportional to its radius, exactly cancelling
the reciprocal radius in the L5 endpoint. These are bounds for
the radius-truncated flat kernels, not global singular weights.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem convolution_add_scaled (V H:Euclidean 2→ℝ)
    (hV:Measurable V)(hH:Measurable H)(hV0:∀z,0≤V z)(hH0:∀z,0≤H z)
    {a:ℝ}(ha:0≤a){k:Euclidean 2→ℝ≥0∞}(hk:Measurable k)(x:Euclidean 2):
    positiveEuclideanConvolution (fun y=>ENNReal.ofReal (V y+a*H y)) k x=
      positiveEuclideanConvolution (fun y=>ENNReal.ofReal (V y)) k x+
        ENNReal.ofReal a*positiveEuclideanConvolution (fun y=>ENNReal.ofReal (H y)) k x:=by
  unfold positiveEuclideanConvolution
  have hk':Measurable (fun y=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
  simp_rw [ENNReal.ofReal_add (hV0 _) (mul_nonneg ha (hH0 _)),ENNReal.ofReal_mul ha,add_mul,mul_assoc]
  have hm:Measurable (fun y:Euclidean 2=>ENNReal.ofReal (V y)*k (x-y)):=
    hV.ennreal_ofReal.mul hk'
  have hm':Measurable (fun y:Euclidean 2=>ENNReal.ofReal (H y)*k (x-y)):=
    hH.ennreal_ofReal.mul hk'
  rw [lintegral_add_left hm,lintegral_const_mul _ hm']

private theorem scaled_log_majorant {r p q N:ℝ}(hr:0<r)(hpq:p.HolderConjugate q)(hN:0≤N)
    (V:Euclidean 2→ℝ)(hV:Measurable V)
    (hM:(∫⁻ x,(ENNReal.ofReal (V x))^p)≤ENNReal.ofReal N)(x:Euclidean 2):
    flatNewtonLogConvolution r V x≤ENNReal.ofReal
      ((N^(1/p)*((1+q)^q*euclideanSurfaceMass 2)^(1/q))*r^(2/q)):=by
  have hq:0<q:=hpq.symm.pos
  have hp:0<p:=hpq.pos
  have hS:0<euclideanSurfaceMass 2:=euclideanSurfaceMass_pos (by norm_num)
  have hK:0≤(1+q)^q*euclideanSurfaceMass 2:=by positivity
  have hE:0≤(1+q)^q*euclideanSurfaceMass 2*r^2:=by positivity
  unfold flatNewtonLogConvolution
  calc
    _≤(∫⁻ y,(ENNReal.ofReal (V y))^p)^(1/p)*
      (ENNReal.ofReal ((1+q)^q*euclideanSurfaceMass 2*r^2))^(1/q):=
      flatLogKernel_holder hpq hr hV.ennreal_ofReal x
    _≤(ENNReal.ofReal N)^(1/p)*(ENNReal.ofReal ((1+q)^q*euclideanSurfaceMass 2*r^2))^(1/q):=by
      gcongr
    _=_:=by
      rw [ENNReal.ofReal_rpow_of_nonneg hN (by positivity : 0≤1/p),
        ENNReal.ofReal_rpow_of_nonneg hE (by positivity : 0≤1/q),
        ←ENNReal.ofReal_mul (Real.rpow_nonneg hN _)]
      congr 1
      rw [Real.mul_rpow hK (sq_nonneg r),show r^2=r^(2:ℝ) by norm_num,
        ←Real.rpow_mul hr.le,show (2:ℝ)*(1/q)=2/q by ring]
      ring

private theorem scaled_annular_log_bound {r M N B:ℝ}(hr:0<r)(hr1:r≤1)
    (hM:0≤M)(hN:0≤N)(hB:0≤B)
    (V H:Euclidean 2→ℝ)(hV:Measurable V)(hH:Measurable H)
    (hV0:∀z,0≤V z)(hH0:∀z,0≤H z)
    (hVM:flatPotentialMomentThreeHalves V≤ENNReal.ofReal M)
    (hHM:flatPotentialMomentFive H≤ENNReal.ofReal N):
    let A:=M^(1/(3/2):ℝ)*((1+3)^(3:ℝ)*euclideanSurfaceMass 2)^(1/3:ℝ)
    let D:=N^(1/5:ℝ)*((1+5/4)^(5/4:ℝ)*euclideanSurfaceMass 2)^(1/(5/4):ℝ)
    ∀x,flatNewtonLogConvolution r (fun y=>V y+(B/r)*H y) x≤
      ENNReal.ofReal ((A+B*D)*r^(3/5:ℝ)):=by
  dsimp only
  let A:=M^(1/(3/2):ℝ)*((1+3)^(3:ℝ)*euclideanSurfaceMass 2)^(1/3:ℝ)
  let D:=N^(1/5:ℝ)*((1+5/4)^(5/4:ℝ)*euclideanSurfaceMass 2)^(1/(5/4):ℝ)
  have hS:0≤euclideanSurfaceMass 2:=(euclideanSurfaceMass_pos (by norm_num)).le
  have hA:0≤A:=by dsimp[A];positivity
  have hD:0≤D:=by dsimp[D];positivity
  have hBr:0≤B/r:=div_nonneg hB hr.le
  have hpq:(3/2:ℝ).HolderConjugate 3:=by rw [Real.holderConjugate_iff];norm_num
  have hpq':(5:ℝ).HolderConjugate (5/4):=by rw [Real.holderConjugate_iff];norm_num
  intro x
  have HV:flatNewtonLogConvolution r V x≤ENNReal.ofReal (A*r^(2/3:ℝ)):=
    scaled_log_majorant hr hpq hM V hV hVM x
  have HH:flatNewtonLogConvolution r H x≤ENNReal.ofReal (D*r^(8/5:ℝ)):=by
    have Hh:=scaled_log_majorant hr hpq' hN H hH hHM x
    rw [show (2/(5/4):ℝ)=8/5 by norm_num] at Hh
    exact Hh
  have hW:flatNewtonLogConvolution r (fun y=>V y+(B/r)*H y) x=
      flatNewtonLogConvolution r V x+ENNReal.ofReal (B/r)*flatNewtonLogConvolution r H x:=
    convolution_add_scaled V H hV hH hV0 hH0 hBr (flatLogKernel_measurable r).ennreal_ofReal x
  rw [hW]
  refine (add_le_add HV (mul_le_mul_of_nonneg_left HH bot_le)).trans ?_
  rw [←ENNReal.ofReal_mul hBr,←ENNReal.ofReal_add
    (mul_nonneg hA (Real.rpow_nonneg hr.le _))
    (mul_nonneg hBr (mul_nonneg hD (Real.rpow_nonneg hr.le _)))]
  apply ENNReal.ofReal_le_ofReal
  have E:(B/r)*(D*r^(8/5:ℝ))=(B*D)*r^(3/5:ℝ):=by
    calc
      _=(B*D)*(r^(8/5:ℝ)/r):=by ring
      _=_:=by rw [←Real.rpow_sub_one hr.ne',show (8/5:ℝ)-1=3/5 by norm_num]
  rw [E,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num : (3/5:ℝ)≤2/3)) hA)) (le_refl _)

private theorem flat_inverse_mixed_moment {r M N B:ℝ}(hr:0<r)(hr1:r≤1)
    (hM:0≤M)(hN:0≤N)(hB:0≤B)
    (V H:Euclidean 2→ℝ)(hV:Measurable V)(hH:Measurable H)
    (hV0:∀z,0≤V z)(hH0:∀z,0≤H z)
    (hVM:flatPotentialMomentThreeHalves V≤ENNReal.ofReal M)
    (hHM:flatPotentialMomentFive H≤ENNReal.ofReal N):
    let N₀:=M^(5/(3/2):ℝ)*(euclideanSurfaceMass 2/(2-15/8))^(5/(15/8):ℝ)
    let N₁:=B^5*N*(euclideanSurfaceMass 2)^5
    (∫⁻ x,flatNewtonInverseConvolution r (fun z=>V z+(B/r)*H z) x^(5:ℝ))≤ENNReal.ofReal (32*(N₀+N₁)):=by
  dsimp only
  let S:=euclideanSurfaceMass 2
  have hS:0<S:=euclideanSurfaceMass_pos (by norm_num)
  let N₀:=M^(5/(3/2):ℝ)*(S/(2-15/8))^(5/(15/8):ℝ)
  let N₁:=B^5*N*S^5
  have hN₀:0≤N₀:=by dsimp[N₀];positivity
  have hN₁:0≤N₁:=by dsimp[N₁];positivity
  have hBr:0≤B/r:=div_nonneg hB hr.le
  let k:=fun y:Euclidean 2=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)
  have hk:Measurable k:=(radialPower_measurable measurableSet_Ioo (-1)).ennreal_ofReal
  let I₀:=flatNewtonInverseConvolution r V
  let I₁:=flatNewtonInverseConvolution r H
  have hI₀:Measurable I₀:=positiveEuclideanConvolution_measurable hV.ennreal_ofReal hk
  have hI₁:Measurable I₁:=positiveEuclideanConvolution_measurable hH.ennreal_ofReal hk
  have HV:(∫⁻ x,I₀ x^(5:ℝ))≤ENNReal.ofReal N₀:=by
    have H:=flatInverseKernel_young_threeHalves_to_five hr hV.ennreal_ofReal
    change (∫⁻ x,I₀ x^(5:ℝ))≤_ at H
    refine H.trans ?_
    calc
      _≤(ENNReal.ofReal M)^(5/(3/2):ℝ)*
        (ENNReal.ofReal (S/(2-15/8)))^(5/(15/8):ℝ):=by
        gcongr
        · exact hVM
        · have E:r^(2-15/8:ℝ)≤1:=Real.rpow_le_one hr.le hr1 (by norm_num)
          change S*(r^(2-15/8:ℝ)/(2-15/8))≤S/(2-15/8)
          rw [←mul_div_assoc]
          exact div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left E hS.le)
            (by norm_num : (0:ℝ)≤2-15/8)
      _=_:=by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity : 0≤S/(2-15/8)) (by norm_num),
          ←ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
  have hkm:(∫⁻ y,k y)=ENNReal.ofReal (S*r):=by
    have E:=flatInverseKernel_lintegral_moment (q:=1) (by norm_num) (by norm_num) hr
    norm_num at E
    simpa [k,S] using E
  have HH:(∫⁻ x,I₁ x^(5:ℝ))≤ENNReal.ofReal (N*(S*r)^5):=by
    have E:=positiveEuclideanConvolution_young_one_five hH.ennreal_ofReal hk
    change (∫⁻ x,I₁ x^(5:ℝ))≤_ at E
    rw [hkm] at E
    refine E.trans ?_
    calc
      _≤ENNReal.ofReal N*(ENNReal.ofReal (S*r))^(5:ℝ):=mul_le_mul_of_nonneg_right hHM bot_le
      _=_:=by rw [ENNReal.rpow_ofNat,←ENNReal.ofReal_pow (by positivity : 0≤S*r),←ENNReal.ofReal_mul hN]
  have HH':(∫⁻ x,(ENNReal.ofReal (B/r)*I₁ x)^5)≤ENNReal.ofReal N₁:=by
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ (hI₁.pow_const 5)]
    simp only [ENNReal.rpow_ofNat] at HH
    refine (mul_le_mul_of_nonneg_left HH bot_le).trans_eq ?_
    rw [←ENNReal.ofReal_pow hBr,←ENNReal.ofReal_mul (pow_nonneg hBr _)]
    congr 1
    dsimp[N₁]
    field_simp [hr.ne']
  have E(x:Euclidean 2):flatNewtonInverseConvolution r (fun z=>V z+(B/r)*H z) x=
      I₀ x+ENNReal.ofReal (B/r)*I₁ x:=
    convolution_add_scaled V H hV hH hV0 hH0 hBr hk x
  simp_rw [E,ENNReal.rpow_ofNat]
  have hI:Measurable (fun x=>I₀ x^5+(ENNReal.ofReal (B/r)*I₁ x)^5):=
    (hI₀.pow_const 5).add ((measurable_const.mul hI₁).pow_const 5)
  have Hsum:(∫⁻ x,(I₀ x+ENNReal.ofReal (B/r)*I₁ x)^5)≤
      (2:ℝ≥0∞)^5*(∫⁻ x,I₀ x^5+(ENNReal.ofReal (B/r)*I₁ x)^5):=by
    rw [←lintegral_const_mul _ hI]
    exact lintegral_mono fun x=>ennreal_add_pow_five_le _ _
  refine Hsum.trans ?_
  rw [lintegral_add_left (hI₀.pow_const 5)]
  simp only [ENNReal.rpow_ofNat] at HV
  refine (mul_le_mul_of_nonneg_left (add_le_add HV HH') bot_le).trans_eq ?_
  rw [←ENNReal.ofReal_add hN₀ hN₁,show (2:ℝ≥0∞)^5=ENNReal.ofReal 32 by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : 0≤(32:ℝ))]

/-- The radius-scaled mixed flat source has actual quantitative
logarithmic and inverse convolution bounds. The boundedness
premise is only pointwise finiteness for an individual source;
the resulting constants depend on the uniform moments alone. -/
theorem annular_scaled_flat_newton_majorants {M N B:ℝ}(hM:0≤M)(hN:0≤N)(hB:0≤B):
    ∃A≥0,∃K≥0,∀r:ℝ,0 < r → r ≤ 1 → ∀(V H:Euclidean 2→ℝ),
      Measurable V→Measurable H→(∀x,0≤V x)→(∀x,0≤H x)→
      (∃Q≥0,∀x,V x≤Q∧H x≤Q)→
      flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→flatPotentialMomentFive H≤ENNReal.ofReal N→
      let W:=fun z=>V z+(B/r)*H z
      (∀x,flatNewtonLogConvolution r W x≤ENNReal.ofReal (A*r^(3/5:ℝ)))∧
      Measurable (flatNewtonInverseMajorant r W)∧(∀x,0≤flatNewtonInverseMajorant r W x)∧
      (∀x,flatNewtonInverseConvolution r W x=ENNReal.ofReal (flatNewtonInverseMajorant r W x))∧
      flatPotentialMomentFive (flatNewtonInverseMajorant r W)≤ENNReal.ofReal K:=by
  let S:=euclideanSurfaceMass 2
  have hS:0<S:=euclideanSurfaceMass_pos (by norm_num)
  let A:=M^(1/(3/2):ℝ)*((1+3)^(3:ℝ)*S)^(1/3:ℝ)
  let D:=N^(1/5:ℝ)*((1+5/4)^(5/4:ℝ)*S)^(1/(5/4):ℝ)
  let N₀:=M^(5/(3/2):ℝ)*(S/(2-15/8))^(5/(15/8):ℝ)
  let N₁:=B^5*N*S^5
  refine ⟨A+B*D,by dsimp[A,D];positivity,32*(N₀+N₁),by dsimp[N₀,N₁];positivity,?_⟩
  intro r hr hr1 V H hV hH hV0 hH0 hBound hVM hHM W
  have hBr:0≤B/r:=div_nonneg hB hr.le
  have hW:Measurable W:=hV.add (hH.const_mul _)
  have hWB:∃Q≥0,∀x,W x≤Q:=by
    obtain ⟨Q,hQ,hBound⟩:=hBound
    refine ⟨Q+(B/r)*Q,by positivity,fun x=>?_⟩
    exact add_le_add (hBound x).1 (mul_le_mul_of_nonneg_left (hBound x).2 hBr)
  have he:∀x,flatNewtonInverseConvolution r W x=ENNReal.ofReal (flatNewtonInverseMajorant r W x):=
    fun x=>(ENNReal.ofReal_toReal (flatNewtonInverseConvolution_ne_top hr W hW hWB x)).symm
  let k:=fun y:Euclidean 2=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)
  have hk:Measurable k:=(radialPower_measurable measurableSet_Ioo (-1)).ennreal_ofReal
  have hQm:Measurable (flatNewtonInverseConvolution r W):=positiveEuclideanConvolution_measurable hW.ennreal_ofReal hk
  refine ⟨scaled_annular_log_bound hr hr1 hM hN hB V H hV hH hV0 hH0 hVM hHM,
    ENNReal.measurable_toReal.comp hQm,fun _=>ENNReal.toReal_nonneg,he,?_⟩
  unfold flatPotentialMomentFive
  simp_rw [←he]
  exact flat_inverse_mixed_moment hr hr1 hM hN hB V H hV hH hV0 hH0 hVM hHM

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end

