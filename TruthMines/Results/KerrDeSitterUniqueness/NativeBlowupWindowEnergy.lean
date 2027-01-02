/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupPhysicalVolume
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralInterior
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessUnitWindow
import Mathlib.Tactic

/-! # The actual interior-window energy input to the blow-up

The away-from-axis density estimate and the weighted unit-window theorem
are applied to a real normalized rectangular window. The true physical
volume change and exact two-dimensional dilation invariance then bound
the actual hyperbolic energy on any rescaled disk contained in that
window. No upper bound on the original total modulus is needed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem physicalEnergy_le_interiorDensity (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z∈interiorDomain2 S) :
    hyperbolicEnergy (physicalCoord S T 1) (physicalCoord S T 3) z≤
      compactnessInteriorDensity S T (physicalTargetPoint S z) := by
  let A := actualTargetBackground S T
  let w := physicalTargetPoint S z
  have hP : gradSq (physicalCoord S T 1) z=
      physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 1) z := by
    simp only [gradSq,physicalGradientDot,pow_two]
  have hG := physicalGradientDot_eq S T hz 1 1
  have hdot : targetGradientDot S.μ A.p A.p w=conformalDot S.μ A.p A.p w := by
    unfold targetGradientDot conformalDot
    simp only [Fin.sum_univ_two,d0,d1,show dxConformal=orbD 0 from rfl,
      show dyConformal=orbD 1 from rfl]
    ring
  have hE : (∑ i : Fin 2,(hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i z)^2)=
      ∑ i : Fin 2,(targetB S.μ A i w)^2 :=
    Finset.sum_congr rfl fun i _=>congrArg (fun x : ℝ=>x^2) (physicalHyperbolicZ_eq S T hz i)
  have hV : 0≤targetPotential A w := by
    unfold targetPotential
    exact mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  unfold hyperbolicEnergy compactnessInteriorDensity
  rw [hP,hG,hE]
  change targetGradientDot S.μ A.p A.p w+_≤_
  rw [hdot]
  linarith [abs_nonneg (A.p w),abs_nonneg (A.q w)]

theorem compactnessInteriorDensity_nonneg (S : Space) (T : GlobalTwist S)
    (z : OrbitPlane) : 0≤compactnessInteriorDensity S T z := by
  let A := actualTargetBackground S T
  have hG : 0≤conformalDot S.μ A.p A.p z := by
    unfold conformalDot
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hV : 0≤targetPotential A z := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hN : 0≤∑ i : Fin 2,(targetB S.μ A i z)^2 :=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  change 0≤|A.p z|+|A.q z|+conformalDot S.μ A.p A.p z+
      (∑ i : Fin 2,(targetB S.μ A i z)^2)+targetPotential A z
  linarith [abs_nonneg (A.p z),abs_nonneg (A.q z)]

/-- Away from the axes, the actual interior density integral is bounded
on every physical unit window, uniformly in the total modulus. -/
theorem compactness_interior_unit_window {Λ J c d : ℝ} (hΛ : 0<Λ) (hJ : J≠0)
    (hc : 0<c) (hcd : c≤d) (hd : d<Real.pi) :
    ∃ C>0,∀ (S : Space) (T : GlobalTwist S),S.Λ=Λ→T.J=J→
      ∀ a b : ℝ,0≤a→a≤b→b≤Real.pi→
      S.μ*(∫ z in Icc a b ×ˢ Icc c d,compactnessInteriorDensity S T z)≤
        C*(1+S.μ*(b-a)) := by
  obtain ⟨K,hK,HK⟩ := compactness_weighted_unit_window hΛ hJ
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd)
    Real.continuous_sin.continuousOn
  let m := Real.sin y
  have hm : 0<m := Real.sin_pos_of_pos_of_lt_pi (hc.trans_le hy.1) (hy.2.trans_lt hd)
  let B := 2*m⁻¹+2*m⁻¹^2
  have hB : 0<B := by dsimp [B]; positivity
  let C := 2*m⁻¹*K+B*Real.pi
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S T hΛ' hJ' a b ha hab hb
  let R := Icc a b ×ˢ Icc c d
  let W := Icc a b ×ˢ Icc (0:ℝ) Real.pi
  let e := compactnessInteriorDensity S T
  let H (z : OrbitPlane) := compactnessEnergy S T z+|S.a z|+|regularLogV S z|
  let F (z : OrbitPlane) := Real.sin z.2*H z
  have hn (z : OrbitPlane) : 0≤H z := by
    unfold H
    linarith [compactnessEnergy_nonneg S T z,abs_nonneg (S.a z),abs_nonneg (regularLogV S z)]
  have hF : Continuous F :=
    (Real.continuous_sin.comp continuous_snd).mul
      (((compactnessEnergy_smooth S T).continuous.add S.a_smooth.continuous.abs).add
        (regularLogV_smooth S).continuous.abs)
  have hRW : R⊆W := fun z hz=>⟨hz.1,hc.le.trans hz.2.1,hz.2.2.trans hd.le⟩
  have hI : IntegrableOn F W volume :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIR := hI.mono_set hRW
  have hE : IntegrableOn e R volume :=
    (compactnessInterior_strip_integrable S T hc hd).mono_set
      (fun z hz=>⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,hz.2⟩)
  have hconst : IntegrableOn (fun _ : OrbitPlane=>B) R volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpt (z : OrbitPlane) (hz : z∈R) : e z≤2*m⁻¹*F z+B := by
    have hsin : m≤Real.sin z.2 := hmin hz.2
    have hh := compactnessInterior_density_le S T ⟨hc.trans_le hz.2.1,hz.2.2.trans_lt hd⟩ hm hsin
    have hcoef : 1≤m⁻¹*Real.sin z.2 := by
      rw [← div_eq_inv_mul,le_div_iff₀ hm,one_mul]
      exact hsin
    have h : H z≤m⁻¹*F z := by
      change H z≤m⁻¹*(Real.sin z.2*H z)
      rw [←mul_assoc]
      exact (le_mul_of_one_le_left (hn z) hcoef)
    have h1 : e z≤2*H z+B := by unfold e H B; linarith
    linarith only [h,h1]
  have hi1 : (∫ z in R,e z)≤∫ z in R,2*m⁻¹*F z+B :=
    setIntegral_mono_on hE ((hIR.const_mul _).add hconst)
      (isClosed_Icc.prod isClosed_Icc).measurableSet hpt
  have hI2 : (∫ z in R,F z)≤∫ z in W,F z := by
    apply setIntegral_mono_set hI _ hRW.eventuallySubset
    filter_upwards [ae_restrict_mem (isClosed_Icc.prod isClosed_Icc).measurableSet] with z hz
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2) (hn z)
  have hvol : volume.real R=(b-a)*(d-c) := by
    unfold R
    rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  rw [integral_add (hIR.const_mul _) hconst,integral_const_mul,integral_const,smul_eq_mul,
    show (volume.restrict R).real univ=volume.real R by simp [measureReal_def],hvol] at hi1
  have hW := HK S T hΛ' hJ' a b ha hab hb
  change S.μ*(∫ z in W,F z)≤K*(1+S.μ*(b-a)) at hW
  have hu : 0≤S.μ*(b-a) := mul_nonneg S.μ_pos.le (sub_nonneg.mpr hab)
  have hyb : d-c≤Real.pi := by linarith
  have hmu1 := mul_le_mul_of_nonneg_left hi1 S.μ_pos.le
  have hmu2 := mul_le_mul_of_nonneg_left hI2 (mul_nonneg S.μ_pos.le (mul_nonneg (by norm_num : (0:ℝ)≤2) (inv_nonneg.mpr hm.le)))
  have hmu3 := mul_le_mul_of_nonneg_left hW (by positivity : 0≤2*m⁻¹)
  have hmu4 := mul_le_mul_of_nonneg_left hyb (mul_nonneg hB.le hu)
  have hmu5 : 0≤B*Real.pi := mul_nonneg hB.le Real.pi_pos.le
  change S.μ*(∫ z in R,e z)≤C*(1+S.μ*(b-a))
  unfold C
  nlinarith only [hmu1,hmu2,hmu3,hmu4,hmu5]

/-- A true finite physical window bounds the exact rescaled hyperbolic
energy on each contained disk, independently of the rescale radius.
This provides the energy input, not the existence of an entire limit. -/
theorem nativeBlowupEnergy_unit_window {Λ J c d : ℝ} (hΛ : 0<Λ) (hJ : J≠0)
    (hc : 0<c) (hcd : c≤d) (hd : d<Real.pi) :
    ∃ C>0,∀ (S : Space) (T : GlobalTwist S),S.Λ=Λ→T.J=J→
      ∀ a b : ℝ,0≤a→a≤b→b≤Real.pi→
      ∀ (z₀ : E₂) (r R : ℝ),0<r→
        ball z₀ (r*R)⊆interiorDomain2 S→
        ball z₀ (r*R)⊆physicalTargetPoint S ⁻¹' (Icc a b ×ˢ Icc c d)→
        (∫ z in ball (0:E₂) R,hyperbolicEnergy (blowupP S T z₀ r) (blowupY S T z₀ r) z)≤
          C*(1+S.μ*(b-a)) := by
  obtain ⟨C,hC,HC⟩ := compactness_interior_unit_window hΛ hJ hc hcd hd
  refine ⟨C,hC,?_⟩
  intro S T hΛ' hJ' a b ha hab hb z₀ r R hr hInt hBall
  let B := Icc a b ×ˢ Icc c d
  let e := compactnessInteriorDensity S T
  have hI : IntegrableOn e B volume :=
    (compactnessInterior_strip_integrable S T hc hd).mono_set
      (fun z hz=>⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,hz.2⟩)
  have hIp := physicalTargetPoint_integrableOn S hI
  have hi : (∫ z in ball z₀ (r*R),hyperbolicEnergy (physicalCoord S T 1) (physicalCoord S T 3) z)≤
      ∫ z in ball z₀ (r*R),e (physicalTargetPoint S z) := by
    apply integral_mono_of_nonneg
      (Eventually.of_forall (hyperbolicEnergy_nonneg _ _)) (hIp.mono_set hBall)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact physicalEnergy_le_interiorDensity S T (hInt hz)
  have hj : (∫ z in ball z₀ (r*R),e (physicalTargetPoint S z))≤
      ∫ z in physicalTargetPoint S ⁻¹' B,e (physicalTargetPoint S z) := by
    exact setIntegral_mono_set hIp (Eventually.of_forall
      (fun z=>compactnessInteriorDensity_nonneg S T _)) hBall.eventuallySubset
  rw [hyperbolicEnergy_blowup_integral S T z₀ hr hInt]
  exact hi.trans (hj.trans (by
    rw [physicalTargetPoint_integral]
    exact HC S T hΛ' hJ' a b ha hab hb))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
