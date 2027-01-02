/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeProjectedFarKernels
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftWeightedNewton
import Mathlib.Tactic

/-! # Far projected kernel for the normal-first radial/signed lift

The actual open-axis lift uses its radial block first. The original
first-radius near theorem and the same measured orbit far bound apply
with the inverse-radius density on the first product factor.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem radialSignedFlatProjection_inverse_first_kernel_bounds (i:ℕ):
    ∃C>0,HasProjectedWeightedKernelBounds (radialSignedFlatProjection i)
      (fun z=>ENNReal.ofReal ((radialSignedFlatProjection i z 0)⁻¹)) i C:=by
  obtain ⟨B,hB,hNear⟩:=radialSignedFlatProjection_weightedNewton_first i
  obtain ⟨D,hD,hcap⟩:=radialInverseOrbit_growth i
  let C:=max B (D*(2+(i:ℝ)))
  have hC:0<C:=hB.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  constructor
  · intro c r f hf
    have H:=hNear c r f hf
    refine le_trans ?_ ((H.trans ?_))
    · apply lintegral_mono
      intro y
      apply le_of_eq
      dsimp only
      ac_rfl
    · gcongr
      exact le_max_left _ _
  · intro c τ k hτ hk f hf
    let A:=Euclidean (i+2)
    let Z:=Euclidean ((i+2)+1)
    let S:=radialSignedFlatProjection i
    let split:=euclideanRadialSignedSplit (i+2)
    let P:=orbitProductDistance (split c).1 (split c).2
    let E:Set (A×ℝ):={z|τ≤P z}
    let G:=fun z:A×ℝ=>ENNReal.ofReal ((P z^(i+k))⁻¹)*f (microscopicEuclidean (‖z.1‖,z.2))
    have hE:MeasurableSet E:=measurableSet_le measurable_const (orbitProductDistance_continuous _ _).measurable
    have hG:Measurable G:=((orbitProductDistance_continuous _ _).measurable.pow_const _).inv.ennreal_ofReal.mul
      (hf.comp (microscopicMeasureEquiv.measurable.comp ((continuous_norm.measurable.comp measurable_fst).prodMk measurable_snd)))
    have hmp:=euclideanRadialSignedSplit_measurePreserving (i+2)
    have hL:(∫⁻ y in {y:Z|τ≤‖c-y‖},ENNReal.ofReal ((S y 0)⁻¹)*
      (ENNReal.ofReal ((‖c-y‖^(i+k))⁻¹)*f (S y)))=
      ∫⁻ z in E,G z ∂(volume.withDensity (radialInverseWeight i)).prod volume:=by
      rw [radialInverse_product_first_lintegral_eq volume i hE hG]
      have hT:MeasurableSet {y:Z|τ≤‖c-y‖}:=measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
      have hWm:Measurable (fun z:A×ℝ=>radialInverseWeight i z.1*G z):=((radialInverseWeight_measurable i).comp measurable_fst).mul hG
      rw [←lintegral_indicator hT,←lintegral_indicator hE,
        ←hmp.lintegral_comp (hWm.indicator hE)]
      apply lintegral_congr
      intro y
      have he:P (split y)=‖c-y‖:=euclideanRadialSignedSplit_distance _ c y
      by_cases hy:τ≤‖c-y‖
      · have hye:split y∈E:=by change τ≤P (split y);rw [he];exact hy
        rw [indicator_of_mem (show y∈{y:Z|τ≤‖c-y‖} from hy),indicator_of_mem hye]
        change ENNReal.ofReal ((S y 0)⁻¹)*(ENNReal.ofReal ((‖c-y‖^(i+k))⁻¹)*f (S y))=
          radialInverseWeight i (split y).1*G (split y)
        unfold G;rw [he]
        rfl
      · rw [indicator_of_notMem (show y∉{y:Z|τ≤‖c-y‖} from hy),
          indicator_of_notMem (show split y∉E by intro h;change τ≤P (split y) at h;rw [he] at h;exact hy h)]
    have HCo:=coarea_source_far_majorant (volume.withDensity (radialInverseWeight i)) volume
      (Ioi 0) univ measurableSet_Ioi MeasurableSet.univ
      (radialInverseOrbit i) Measure.dirac (fun _=>inferInstance) (fun _=>inferInstance)
      (fun (_:A×ℝ→ℝ≥0∞) hF=>by simpa only [Measure.restrict_univ] using lintegral_radialInverse_signed hF)
      norm id continuous_norm.measurable measurable_id (split c).1 (split c).2
      (abs_norm_sub_norm_le _) (fun x=>by simp [Real.norm_eq_abs])
      (fun r hr=>radialInverseOrbit_ae_norm _ hr) (fun t _=>by simp [ae_dirac_eq])
      i 0 k hk hD.le zero_le_one hτ
      (fun r hr s hs=>hcap _ r s hr hs) (fun t _ s hs=>signedOrbit_growth (split c).2 t s hs)
      (fun z=>f (microscopicEuclidean z)) (hf.comp microscopicMeasureEquiv.measurable)
    change (∫⁻ y in {y:Z|τ≤‖c-y‖},ENNReal.ofReal ((S y 0)⁻¹)*
      (ENNReal.ofReal ((‖c-y‖^(i+k))⁻¹)*f (S y)))≤_
    rw [hL]
    have HCo':(∫⁻ z in E,G z ∂(volume.withDensity (radialInverseWeight i)).prod volume)≤
      ∫⁻ r in Ioi (0:ℝ),∫⁻ t:ℝ,
        ENNReal.ofReal (D*(1+((i+k:ℕ):ℝ)/k)*
          ((max (meridionalDistance ‖(split c).1‖ (split c).2 r t) τ)^k)⁻¹)*f (microscopicEuclidean (r,t)):=by
      simpa only [E,G,P,Nat.add_zero,mul_one,id_eq,Measure.restrict_univ] using HCo
    apply HCo'.trans
    apply (setLIntegral_le_lintegral _ _).trans
    let K:ℝ:=D*(1+((i+k:ℕ):ℝ)/k)
    let Hf:=fun y:Euclidean 2=>ENNReal.ofReal (K*((max ‖S c-y‖ τ)^k)⁻¹)*f y
    have hfm:Measurable Hf:=by unfold Hf K;fun_prop
    have hEq:=microscopicMeasureEquiv_preserving.lintegral_comp hfm
    change (∫⁻ z:ℝ×ℝ,Hf (microscopicEuclidean z))=∫⁻ y,Hf y at hEq
    have hFP:Measurable (fun z:ℝ×ℝ=>Hf (microscopicEuclidean z)):=hfm.comp microscopicMeasureEquiv.measurable
    rw [Measure.volume_eq_prod,lintegral_prod _ hFP.aemeasurable] at hEq
    simp_rw [meridionalDistance_eq_norm]
    change (∫⁻ r:ℝ,∫⁻ t:ℝ,Hf (microscopicEuclidean (r,t)))≤_
    rw [hEq]
    unfold positiveEuclideanConvolution
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [(volume:Measure (Euclidean 2)).ae_ne (S c)] with y hy
    have hd:0<‖S c-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have hK:0≤K:=by unfold K;positivity
    have hKle:K≤C:=by
      refine le_trans ?_ (le_max_right _ _)
      unfold K
      apply mul_le_mul_of_nonneg_left _ hD.le
      have hk1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
      have hk0:0<(k:ℝ):=by positivity
      push_cast
      have hL:(i:ℝ)≤(i:ℝ)*(k:ℝ):=by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sub_nonneg.mpr hk1)]
      have hQ:((i:ℝ)+(k:ℝ))/(k:ℝ)≤1+(i:ℝ):=(div_le_iff₀ hk0).2 (by linarith only [hL])
      linarith
    unfold Hf flatCappedKernel
    rw [indicator_of_mem (show ‖S c-y‖∈Ioi (0:ℝ) from hd),
      Real.rpow_neg ((norm_nonneg _).trans (le_max_right _ _)),Real.rpow_natCast,
      max_comm τ _,ENNReal.ofReal_mul hK]
    calc
      ENNReal.ofReal K*ENNReal.ofReal (((max ‖S c-y‖ τ)^k)⁻¹)*f y≤
        ENNReal.ofReal C*ENNReal.ofReal (((max ‖S c-y‖ τ)^k)⁻¹)*f y:=by gcongr
      _=_:=by ac_rfl

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
