/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftFlatKernelBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitFarBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatCappedKernelMoments
import Mathlib.Tactic

/-! # Actual projected far-field kernels and one inverse-radius weight

For the three Euclidean radial/signed block charts, the coarea disintegration
and the far orbit estimate give the capped *flat* inverse-power kernel.
The additional inverse radius is the literal second radial coordinate, not
a general weight class. The near weighted inverse estimate is also retained.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- The same product-orbit disintegration as the near estimate, now on
the complement of a positive-radius ball. -/
theorem coarea_source_far_majorant {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)(I J:Set ℝ)(hI:MeasurableSet I)(hJ:MeasurableSet J)
    (α:ℝ→Measure A)(β:ℝ→Measure B)
    (hα:∀r,IsFiniteMeasure (α r))(hβ:∀t,IsFiniteMeasure (β t))
    (hCo:∀F:A×B→ℝ≥0∞,Measurable F→
      (∫⁻ z,F z ∂μ.prod ν)=∫⁻ r in I,∫⁻ t in J,∫⁻ z,F z ∂(α r).prod (β t))
    (u:A→ℝ)(v:B→ℝ)(hum:Measurable u)(hvm:Measurable v)
    (a:A)(b:B)
    (hu:∀x,|u a-u x|≤‖a-x‖)(hv:∀y,|v b-v y|≤‖b-y‖)
    (hur:∀r∈I,∀ᵐ x ∂α r,u x=r)(hvt:∀t∈J,∀ᵐ y ∂β t,v y=t)
    (m n k:ℕ)(hk:0<k){C D τ:ℝ}(hC:0≤C)(hD:0≤D)(hτ:0<τ)
    (hμ:∀r∈I,∀s>0,α r {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀t∈J,∀s>0,β t {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (f:ℝ×ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ z in {z|τ≤orbitProductDistance a b z},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n+k))⁻¹)*f (u z.1,v z.2) ∂μ.prod ν)≤
      ∫⁻ r in I,∫⁻ t in J,
        ENNReal.ofReal ((C*D)*(1+((m+n+k:ℕ):ℝ)/k)*
          ((max (meridionalDistance (u a) (v b) r t) τ)^k)⁻¹)*f (r,t):=by
  let P:=orbitProductDistance a b
  let E:Set (A×B):={z|τ≤P z}
  let F:=fun z=>ENNReal.ofReal ((P z^(m+n+k))⁻¹)*f (u z.1,v z.2)
  have hEm:MeasurableSet E:=measurableSet_le measurable_const (orbitProductDistance_continuous a b).measurable
  have hPm:Measurable (fun z=>ENNReal.ofReal ((P z^(m+n+k))⁻¹)):=
    ((orbitProductDistance_continuous a b).measurable.pow_const _).inv.ennreal_ofReal
  have hFm:Measurable F:=hPm.mul (hf.comp ((hum.comp measurable_fst).prodMk (hvm.comp measurable_snd)))
  change (∫⁻ z in E,F z ∂μ.prod ν)≤_
  rw [←lintegral_indicator hEm,hCo _ (hFm.indicator hEm)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hI] with r hr
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hJ] with t ht
  have :=hα r
  have :=hβ t
  rw [lintegral_indicator hEm]
  have H:(∀ᵐ z ∂(α r).prod (β t),u z.1=r ∧ v z.2=t):=by
    have hm:MeasurableSet {z:A×B | u z.1=r ∧ v z.2=t}:=
      (measurableSet_eq_fun (hum.comp measurable_fst) (measurable_const : Measurable (fun _ : A×B=>r))).inter
      (measurableSet_eq_fun (hvm.comp measurable_snd) (measurable_const : Measurable (fun _ : A×B=>t)))
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hur r hr] with x hx
    filter_upwards [hvt t ht] with y hy
    exact ⟨hx,hy⟩
  have hEq:F=ᵐ[((α r).prod (β t)).restrict E]
      (fun z=>ENNReal.ofReal ((P z^(m+n+k))⁻¹)*f (r,t)):=by
    filter_upwards [H.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    simp only [F,hz.1,hz.2]
  rw [lintegral_congr_ae hEq,lintegral_mul_const _ hPm]
  gcongr
  exact (product_orbit_far_kernel (α r) (β t) a b m n k hk
    hC hD hτ (hμ r hr) (hν t ht)
    (product_orbit_ae_separation (α r) (β t) u v hum hvm a b r t hu hv (hur r hr) (hvt t ht)))

private theorem weighted_block_kernel_lintegral {n:ℕ}{A B:Type*}
    [NormedAddCommGroup A][NormedAddCommGroup B][MeasurableSpace A][MeasurableSpace B]
    [BorelSpace A][BorelSpace B][SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν](split:Euclidean n→A×B)
    (hmp:MeasurePreserving split volume (μ.prod ν))
    (hD:∀x y,orbitProductDistance (split x).1 (split x).2 (split y)=‖x-y‖)
    (w:B→ℝ≥0∞)(hw:Measurable w)
    {u:A→ℝ}{v:B→ℝ}(hu:Measurable u)(hv:Measurable v)
    (c:Euclidean n)(s:Set ℝ)(hs:MeasurableSet s)(k:ℕ){f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ y in {y|‖c-y‖∈s},w (split y).2*
      (ENNReal.ofReal ((‖c-y‖^k)⁻¹)*f (microscopicEuclidean (u (split y).1,v (split y).2))))=
    ∫⁻ z in {z|orbitProductDistance (split c).1 (split c).2 z∈s},
      ENNReal.ofReal ((orbitProductDistance (split c).1 (split c).2 z^k)⁻¹)*
        f (microscopicEuclidean (u z.1,v z.2)) ∂μ.prod (ν.withDensity w):=by
  let P:=orbitProductDistance (split c).1 (split c).2
  let E:Set (A×B):={z|P z∈s}
  let F:=fun z:A×B=>ENNReal.ofReal ((P z^k)⁻¹)*f (microscopicEuclidean (u z.1,v z.2))
  have hE:MeasurableSet E:=(orbitProductDistance_continuous _ _).measurable hs
  have hF:Measurable F:=((Measurable.inv (Measurable.pow_const
    (orbitProductDistance_continuous _ _).measurable _)).ennreal_ofReal).mul
    (hf.comp (microscopicMeasureEquiv.measurable.comp
      ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd))))
  change _=∫⁻ z in E,F z ∂μ.prod (ν.withDensity w)
  rw [prod_withDensity_right hw,restrict_withDensity hE]
  change _=∫⁻ z,F z ∂((μ.prod ν).restrict E).withDensity (w ∘ Prod.snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp measurable_snd) hF]
  have hS:MeasurableSet {y:Euclidean n|‖c-y‖∈s}:=(continuous_const.sub continuous_id).norm.measurable hs
  rw [←lintegral_indicator hE,←hmp.lintegral_comp (((hw.comp measurable_snd).mul hF).indicator hE),
    ←lintegral_indicator hS]
  apply lintegral_congr
  intro y
  have he:P (split y)=‖c-y‖:=hD c y
  by_cases hy:‖c-y‖∈s
  · have hye:split y∈E:=by change P (split y)∈s;rw [he];exact hy
    rw [indicator_of_mem (show y∈{y:Euclidean n|‖c-y‖∈s} from hy),indicator_of_mem hye]
    simp only [Pi.mul_apply,Function.comp_apply,F,he]
  · rw [indicator_of_notMem (show y∉{y:Euclidean n|‖c-y‖∈s} from hy),
      indicator_of_notMem (show split y∉E by intro h;change P (split y)∈s at h;rw [he] at h;exact hy h)]

/-- Actual near weighted and far capped kernels for a fixed projection.
The degree m is the angular-cap exponent (lowered by one for an inverse
source radius). -/
def HasProjectedWeightedKernelBounds {n:ℕ}(projection:Euclidean n→Euclidean 2)
    (w:Euclidean n→ℝ≥0∞)(m:ℕ)(C:ℝ):Prop:=
  (∀ c r f,Measurable f→
    (∫⁻ y in ball c r,w y*(ENNReal.ofReal ((‖c-y‖^(m+1))⁻¹)*f (projection y)))≤
      ENNReal.ofReal C*positiveEuclideanConvolution f
        (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c)) ∧
  (∀ c τ (k:ℕ),0<τ→0<k→∀ f,Measurable f→
    (∫⁻ y in {y|τ≤‖c-y‖},w y*(ENNReal.ofReal ((‖c-y‖^(m+k))⁻¹)*f (projection y)))≤
      ENNReal.ofReal C*positiveEuclideanConvolution f
        (fun y=>ENNReal.ofReal (flatCappedKernel τ (k:ℝ) y)) (projection c))

private theorem actual_weighted_projected_kernel_bounds {n:ℕ}{A B:Type*}
    [NormedAddCommGroup A][NormedAddCommGroup B][MeasurableSpace A][MeasurableSpace B]
    [BorelSpace A][BorelSpace B][SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν](split:Euclidean n→A×B)
    (hmp:MeasurePreserving split volume (μ.prod ν))
    (hD:∀x y,orbitProductDistance (split x).1 (split x).2 (split y)=‖x-y‖)
    (w:B→ℝ≥0∞)(hw:Measurable w)
    (u:A→ℝ)(v:B→ℝ)(hu:Measurable u)(hv:Measurable v)
    (I J:Set ℝ)(hI:MeasurableSet I)(hJ:MeasurableSet J)
    (α:ℝ→Measure A)(β:ℝ→Measure B)
    (hα:∀r,IsFiniteMeasure (α r))(hβ:∀t,IsFiniteMeasure (β t))
    (hCo:∀F:A×B→ℝ≥0∞,Measurable F→
      (∫⁻ z,F z ∂μ.prod (ν.withDensity w))=∫⁻ r in I,∫⁻ t in J,∫⁻ z,F z ∂(α r).prod (β t))
    (hU:∀a x,|u a-u x|≤‖a-x‖)(hV:∀b y,|v b-v y|≤‖b-y‖)
    (hur:∀r∈I,∀ᵐ x ∂α r,u x=r)(hvt:∀t∈J,∀ᵐ y ∂β t,v y=t)
    (m l:ℕ){C D:ℝ}(hC:0≤C)(hD':0≤D)
    (hμ:∀a r,r∈I→∀s>0,α r {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀b t,t∈J→∀s>0,β t {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^l)):
    HasProjectedWeightedKernelBounds
      (fun z=>microscopicEuclidean (u (split z).1,v (split z).2))
      (fun z=>w (split z).2) (m+l) ((C*D)*(2+(m+l:ℕ))) :=by
  let P:=fun z=>microscopicEuclidean (u (split z).1,v (split z).2)
  have hb(c:Euclidean n)(r:ℝ):{y:Euclidean n|‖c-y‖∈Iio r}=ball c r:=by
    ext y;simp [mem_ball,dist_eq_norm,norm_sub_rev]
  constructor
  · intro c r f hf
    rw [←hb,weighted_block_kernel_lintegral μ ν split hmp hD w hw hu hv c _ measurableSet_Iio _ hf]
    have H:=coarea_source_majorant μ (ν.withDensity w) I J hI hJ α β hα hβ hCo
      u v hu hv (split c).1 (split c).2 (hU _) (hV _) hur hvt m l 1 (R:=r) hC hD'
      (hμ _) (hν _) (fun z=>f (microscopicEuclidean z)) (hf.comp microscopicMeasureEquiv.measurable)
    apply H.trans
    apply (setLIntegral_le_lintegral _ _).trans
    apply (lintegral_mono fun _=>setLIntegral_le_lintegral _ _).trans
    exact orbitPotentialMajorant_inverse_convolution (m+l) (mul_nonneg hC hD') _ _ hf
  · intro c τ k hτ hk f hf
    rw [show {y:Euclidean n|τ≤‖c-y‖}={y|‖c-y‖∈Ici τ} by rfl,
      weighted_block_kernel_lintegral μ ν split hmp hD w hw hu hv c _ measurableSet_Ici _ hf]
    have H:=coarea_source_far_majorant μ (ν.withDensity w) I J hI hJ α β hα hβ hCo
      u v hu hv (split c).1 (split c).2 (hU _) (hV _) hur hvt m l k hk hC hD' hτ
      (hμ _) (hν _) (fun z=>f (microscopicEuclidean z)) (hf.comp microscopicMeasureEquiv.measurable)
    apply H.trans
    apply (setLIntegral_le_lintegral _ _).trans
    apply (lintegral_mono fun _=>setLIntegral_le_lintegral _ _).trans
    let K:ℝ:=(C*D)*(1+((m+l+k:ℕ):ℝ)/k)
    let F:=fun y:Euclidean 2=>ENNReal.ofReal (K*((max ‖P c-y‖ τ)^k)⁻¹)*f y
    have hFm:Measurable F:=by unfold F K;fun_prop
    have hE:=microscopicMeasureEquiv_preserving.lintegral_comp hFm
    change (∫⁻ z:ℝ×ℝ,F (microscopicEuclidean z))=∫⁻ y,F y at hE
    have hFP:Measurable (fun z:ℝ×ℝ=>F (microscopicEuclidean z)):=hFm.comp microscopicMeasureEquiv.measurable
    rw [Measure.volume_eq_prod,lintegral_prod _ hFP.aemeasurable] at hE
    simp_rw [meridionalDistance_eq_norm]
    change (∫⁻ r:ℝ,∫⁻ t:ℝ,F (microscopicEuclidean (r,t)))≤_
    rw [hE]
    unfold positiveEuclideanConvolution
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [(volume:Measure (Euclidean 2)).ae_ne (P c)] with y hy
    have hd:0<‖P c-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have hK:0≤K:=by unfold K;positivity
    have hKle:K≤(C*D)*(2+(m+l:ℕ)):=by
      unfold K;apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hD')
      have hk1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
      have hk0:0<(k:ℝ):=by positivity
      push_cast
      have hL:(m:ℝ)+(l:ℝ)≤((m:ℝ)+(l:ℝ))*(k:ℝ):=by nlinarith [mul_nonneg (show 0≤(m:ℝ)+(l:ℝ) by positivity) (sub_nonneg.mpr hk1)]
      have hQ:((m:ℝ)+(l:ℝ)+(k:ℝ))/(k:ℝ)≤1+(m:ℝ)+(l:ℝ):= (div_le_iff₀ hk0).2 (by linarith only [hL])
      linarith
    unfold F flatCappedKernel
    rw [indicator_of_mem (show ‖P c-y‖∈Ioi (0:ℝ) from hd),
      Real.rpow_neg ((norm_nonneg _).trans (le_max_right _ _)),Real.rpow_natCast,
      max_comm τ _,ENNReal.ofReal_mul hK]
    calc
      ENNReal.ofReal K*ENNReal.ofReal (((max ‖P c-y‖ τ)^k)⁻¹)*f y≤
        ENNReal.ofReal ((C*D)*(2+(m+l:ℕ)))*ENNReal.ofReal (((max ‖P c-y‖ τ)^k)⁻¹)*f y:=by gcongr
      _=_:=by ac_rfl


/-- Signed/radial lift, including the genuine three-dimensional case. -/
theorem signedRadialFlatProjection_weighted_kernel_bounds (j:ℕ):
    ∃C>0,HasProjectedWeightedKernelBounds (signedRadialFlatProjection j)
      (fun _=>1) (j+1) C:=by
  obtain ⟨D,hD,hcap⟩:=radialOrbit_growth j
  refine ⟨(1*D)*(2+(0+(j+1):ℕ)),by positivity,?_⟩
  have H:=actual_weighted_projected_kernel_bounds volume volume (euclideanSignedRadialSplit (j+2))
    (euclideanSignedRadialSplit_measurePreserving _) (euclideanSignedRadialSplit_distance _)
    (fun _=>1) measurable_const id norm measurable_id continuous_norm.measurable
    univ (Ioi 0) MeasurableSet.univ measurableSet_Ioi Measure.dirac (radialOrbit j)
    (fun _=>inferInstance) (fun _=>inferInstance)
    (fun _ hF=>by simpa only [Measure.restrict_univ,withDensity_const,one_smul] using lintegral_signed_radialOrbit hF)
    (fun a x=>by simp [Real.norm_eq_abs]) abs_norm_sub_norm_le
    (fun r _=>by simp [ae_dirac_eq]) (fun t ht=>radialOrbit_ae_norm _ ht)
    0 (j+1) zero_le_one hD.le
    (fun a r _ s hs=>signedOrbit_growth a r s hs) (fun a r hr s hs=>hcap a r s hr hs)
  unfold signedRadialFlatProjection
  simpa only [id_eq,Nat.zero_add] using H

/-- Radial/signed lift in the other three-dimensional orientation. -/
theorem radialSignedFlatProjection_weighted_kernel_bounds (i:ℕ):
    ∃C>0,HasProjectedWeightedKernelBounds (radialSignedFlatProjection i)
      (fun _=>1) (i+1) C:=by
  obtain ⟨C,hC,hcap⟩:=radialOrbit_growth i
  refine ⟨(C*1)*(2+(i+1+0:ℕ)),by positivity,?_⟩
  unfold radialSignedFlatProjection
  exact actual_weighted_projected_kernel_bounds volume volume (euclideanRadialSignedSplit (i+2))
    (euclideanRadialSignedSplit_measurePreserving _) (euclideanRadialSignedSplit_distance _)
    (fun _=>1) measurable_const norm id continuous_norm.measurable measurable_id
    (Ioi 0) univ measurableSet_Ioi MeasurableSet.univ (radialOrbit i) Measure.dirac
    (fun _=>inferInstance) (fun _=>inferInstance)
    (fun _ hF=>by simpa only [Measure.restrict_univ,withDensity_const,one_smul] using lintegral_radialOrbit_signed hF)
    abs_norm_sub_norm_le (fun a x=>by simp [Real.norm_eq_abs])
    (fun r hr=>radialOrbit_ae_norm _ hr) (fun t _=>by simp [ae_dirac_eq])
    (i+1) 0 hC.le zero_le_one
    (fun a r hr s hs=>hcap a r s hr hs) (fun a r _ s hs=>signedOrbit_growth a r s hs)

/-- Double radial lift, in particular the genuine four-dimensional corner. -/
theorem doubleRadialFlatProjection_weighted_kernel_bounds (i j:ℕ):
    ∃C>0,HasProjectedWeightedKernelBounds (doubleRadialFlatProjection i j)
      (fun _=>1) (i+1+(j+1)) C:=by
  obtain ⟨C,hC,hcap⟩:=radialOrbit_growth i
  obtain ⟨D,hD,hcap'⟩:=radialOrbit_growth j
  refine ⟨(C*D)*(2+(i+1+(j+1):ℕ)),by positivity,?_⟩
  unfold doubleRadialFlatProjection
  exact actual_weighted_projected_kernel_bounds volume volume (euclideanTwoBlockSplit (i+2) (j+2))
    (euclideanTwoBlockSplit_measurePreserving _ _) (euclideanTwoBlockSplit_distance _ _)
    (fun _=>1) measurable_const norm norm continuous_norm.measurable continuous_norm.measurable
    (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi (radialOrbit i) (radialOrbit j)
    (fun _=>inferInstance) (fun _=>inferInstance)
    (fun _ hF=>by simpa only [withDensity_const,one_smul] using lintegral_double_radialOrbit hF)
    abs_norm_sub_norm_le abs_norm_sub_norm_le
    (fun r hr=>radialOrbit_ae_norm _ hr) (fun t ht=>radialOrbit_ae_norm _ ht)
    (i+1) (j+1) hC.le hD.le
    (fun a r hr s hs=>hcap a r s hr hs) (fun a r hr s hs=>hcap' a r s hr hs)

/-- The actual inverse second radial coordinate costs one kernel degree. -/
theorem signedRadialFlatProjection_inverse_weight_kernel_bounds (j:ℕ):
    ∃C>0,HasProjectedWeightedKernelBounds (signedRadialFlatProjection j)
      (fun z=>ENNReal.ofReal ((signedRadialFlatProjection j z 1)⁻¹)) j C:=by
  obtain ⟨D,hD,hcap⟩:=radialInverseOrbit_growth j
  refine ⟨(1*D)*(2+(0+j:ℕ)),by positivity,?_⟩
  have hW:(fun z=>radialInverseWeight j (euclideanSignedRadialSplit (j+2) z).2)=
      (fun z=>ENNReal.ofReal ((signedRadialFlatProjection j z 1)⁻¹)):=by
    funext z;unfold radialInverseWeight signedRadialFlatProjection microscopicEuclidean;rfl
  rw [←hW]
  have H:=actual_weighted_projected_kernel_bounds volume volume (euclideanSignedRadialSplit (j+2))
    (euclideanSignedRadialSplit_measurePreserving _) (euclideanSignedRadialSplit_distance _)
    (radialInverseWeight j) (radialInverseWeight_measurable j) id norm measurable_id continuous_norm.measurable
    univ (Ioi 0) MeasurableSet.univ measurableSet_Ioi Measure.dirac (radialInverseOrbit j)
    (fun _=>inferInstance) (fun _=>inferInstance)
    (fun _ hF=>by simpa only [Measure.restrict_univ] using lintegral_signed_radialInverse hF)
    (fun a x=>by simp [Real.norm_eq_abs]) abs_norm_sub_norm_le
    (fun r _=>by simp [ae_dirac_eq]) (fun t ht=>radialInverseOrbit_ae_norm _ ht)
    0 j zero_le_one hD.le
    (fun a r _ s hs=>signedOrbit_growth a r s hs) (fun a r hr s hs=>hcap a r s hr hs)
  unfold signedRadialFlatProjection
  simpa only [id_eq,Nat.zero_add] using H

/-- The actual corner with one inverse second radial coordinate. -/
theorem doubleRadialFlatProjection_inverse_weight_kernel_bounds (i j:ℕ):
    ∃C>0,HasProjectedWeightedKernelBounds (doubleRadialFlatProjection i j)
      (fun z=>ENNReal.ofReal ((doubleRadialFlatProjection i j z 1)⁻¹)) (i+1+j) C:=by
  obtain ⟨C,hC,hcap⟩:=radialOrbit_growth i
  obtain ⟨D,hD,hcap'⟩:=radialInverseOrbit_growth j
  refine ⟨(C*D)*(2+(i+1+j:ℕ)),by positivity,?_⟩
  have hW:(fun z=>radialInverseWeight j (euclideanTwoBlockSplit (i+2) (j+2) z).2)=
      (fun z=>ENNReal.ofReal ((doubleRadialFlatProjection i j z 1)⁻¹)):=by
    funext z;unfold radialInverseWeight doubleRadialFlatProjection microscopicEuclidean;rfl
  rw [←hW]
  exact actual_weighted_projected_kernel_bounds volume volume (euclideanTwoBlockSplit (i+2) (j+2))
    (euclideanTwoBlockSplit_measurePreserving _ _) (euclideanTwoBlockSplit_distance _ _)
    (radialInverseWeight j) (radialInverseWeight_measurable j)
    norm norm continuous_norm.measurable continuous_norm.measurable
    (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi (radialOrbit i) (radialInverseOrbit j)
    (fun _=>inferInstance) (fun _=>inferInstance) (fun _ hF=>lintegral_double_radialInverse_second hF)
    abs_norm_sub_norm_le abs_norm_sub_norm_le
    (fun r hr=>radialOrbit_ae_norm _ hr) (fun t ht=>radialInverseOrbit_ae_norm _ ht)
    (i+1) j hC.le hD.le
    (fun a r hr s hs=>hcap a r s hr hs) (fun a r hr s hs=>hcap' a r s hr hs)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
