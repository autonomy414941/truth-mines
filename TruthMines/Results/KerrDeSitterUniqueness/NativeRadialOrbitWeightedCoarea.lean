/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitFlatBounds
import Mathlib.Tactic

/-! # A single inverse source-radius factor under Euclidean coarea

Ordinary Euclidean Lebesgue integration with the literal factor
1/|y| is expressed by the inverse-radius angular measure. This is the
elementary cap-growth estimate, not a weighted Calderón-Zygmund theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def radialInverseWeight (k:ℕ)(x:Euclidean (k+2)):ℝ≥0∞:=ENNReal.ofReal (‖x‖⁻¹)

theorem radialInverseWeight_measurable (k:ℕ):Measurable (radialInverseWeight k):=
  continuous_norm.measurable.inv.ennreal_ofReal

theorem radialInverseOrbit_lintegral_eq {k:ℕ}(r:ℝ){f:Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂radialInverseOrbit k r)=ENNReal.ofReal (r^k)*
      ∫⁻ w:UnitSphere (k+2),f (r•(w:Euclidean (k+2))) ∂surfaceMeasure (k+2):=by
  unfold radialInverseOrbit
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf (by fun_prop)]

theorem radialInverseOrbit_lintegral_measurable {A:Type*}[MeasurableSpace A] {k:ℕ}
    {f:A×Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    Measurable (fun z:A×ℝ=>∫⁻ x,f (z.1,x) ∂radialInverseOrbit k z.2):=by
  have E(z:A×ℝ): (∫⁻ x,f (z.1,x) ∂radialInverseOrbit k z.2)=
      ENNReal.ofReal (z.2^k)*(∫⁻ w:UnitSphere (k+2),
        f (z.1,z.2•(w:Euclidean (k+2))) ∂surfaceMeasure (k+2)):=
    radialInverseOrbit_lintegral_eq _ (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [E]
  refine Measurable.mul (by fun_prop) ?_
  have hG:Measurable (fun p:(A×ℝ)×UnitSphere (k+2)=>
      f (p.1.1,p.1.2•(p.2:Euclidean (k+2)))):=
    hf.comp ((measurable_fst.fst).prodMk (by fun_prop))
  exact hG.lintegral_prod_right'

theorem lintegral_radialInverseOrbit {k:ℕ}{f:Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂volume.withDensity (radialInverseWeight k))=
      ∫⁻ r in Ioi (0:ℝ),∫⁻ x,f x ∂radialInverseOrbit k r:=by
  rw [lintegral_withDensity_eq_lintegral_mul _ (radialInverseWeight_measurable _) hf]
  rw [lintegral_radialOrbit ((radialInverseWeight_measurable _).mul hf)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr':0<r:=hr
  have H:∀ᵐ x ∂radialOrbit k r,radialInverseWeight k x*f x=ENNReal.ofReal (r⁻¹)*f x:=by
    filter_upwards [radialOrbit_ae_norm k hr'] with x hx
    simp [radialInverseWeight,hx]
  change (∫⁻ x,radialInverseWeight k x*f x ∂radialOrbit k r)=_
  rw [lintegral_congr_ae H,lintegral_const_mul _ hf,radialInverseOrbit_eq _ hr',
    lintegral_smul_measure,smul_eq_mul]

theorem lintegral_double_radialInverse_second {i j:ℕ}
    {f:Euclidean (i+2)×Euclidean (j+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ z,f z ∂volume.prod (volume.withDensity (radialInverseWeight j)))=
      ∫⁻ r in Ioi (0:ℝ),∫⁻ t in Ioi (0:ℝ),
        ∫⁻ z,f z ∂(radialOrbit i r).prod (radialInverseOrbit j t):=by
  let A:=Euclidean (i+2)
  let B:=Euclidean (j+2)
  let F:=fun z:A×ℝ=>∫⁻ y,f (z.1,y) ∂radialInverseOrbit j z.2
  have hFm:Measurable F:=radialInverseOrbit_lintegral_measurable hf
  let τ:=volume.restrict (Ioi (0:ℝ))
  have Fm(s:ℝ):Measurable (fun x:A=>F (x,s)):=hFm.comp (measurable_id.prodMk measurable_const)
  have hFm2:Measurable (fun z:ℝ×ℝ=>∫⁻ x,F (x,z.2) ∂radialOrbit i z.1):=by
    have H:=radialOrbit_lintegral_measurable (k:=i) (A:=ℝ) (hFm.comp measurable_swap)
    exact H.comp measurable_swap
  calc
    _=∫⁻ x:A,∫⁻ y:B,f (x,y) ∂volume.withDensity (radialInverseWeight j):=
      lintegral_prod _ hf.aemeasurable
    _=∫⁻ x:A,∫⁻ t,F (x,t) ∂τ:=by
      apply lintegral_congr;intro x
      exact lintegral_radialInverseOrbit (hf.comp (measurable_const.prodMk measurable_id))
    _=∫⁻ t,(∫⁻ x:A,F (x,t)) ∂τ:=
      lintegral_lintegral_swap (f:=fun x t=>F (x,t)) hFm.aemeasurable
    _=∫⁻ t,∫⁻ r,(∫⁻ x:A,F (x,t) ∂radialOrbit i r) ∂τ ∂τ:=by
      apply lintegral_congr;intro t
      exact lintegral_radialOrbit (Fm t)
    _=∫⁻ r,∫⁻ t,(∫⁻ x:A,F (x,t) ∂radialOrbit i r) ∂τ ∂τ:=
      lintegral_lintegral_swap (f:=fun t r=>∫⁻ x:A,F (x,t) ∂radialOrbit i r)
        (hFm2.comp measurable_swap).aemeasurable
    _=_:=by
      apply lintegral_congr;intro r
      apply lintegral_congr;intro t
      unfold F
      exact (lintegral_prod (μ:=radialOrbit i r) (ν:=radialInverseOrbit j t) _ hf.aemeasurable).symm

theorem lintegral_signed_radialInverse {j:ℕ}{f:ℝ×Euclidean (j+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ z,f z ∂volume.prod (volume.withDensity (radialInverseWeight j)))=
      ∫⁻ r:ℝ,∫⁻ t in Ioi (0:ℝ),∫⁻ z,f z ∂(Measure.dirac r).prod (radialInverseOrbit j t):=by
  rw [lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro r
  rw [lintegral_radialInverseOrbit (f:=fun y=>f (r,y)) (hf.comp (measurable_const.prodMk measurable_id))]
  apply lintegral_congr
  intro t
  rw [lintegral_prod _ hf.aemeasurable,lintegral_dirac]

/-- Actual ordinary product integration with the inverse source radius,
including restriction to a nonradial ball. -/
theorem radialInverse_product_lintegral_eq {A:Type*}[MeasurableSpace A]
    (μ:Measure A)[SFinite μ](j:ℕ)
    {E:Set (A×Euclidean (j+2))}(hE:MeasurableSet E)
    {F:A×Euclidean (j+2)→ℝ≥0∞}(hF:Measurable F):
    (∫⁻ z in E,F z ∂μ.prod (volume.withDensity (radialInverseWeight j)))=
      ∫⁻ z in E,radialInverseWeight j z.2*F z ∂μ.prod volume:=by
  rw [prod_withDensity_right (radialInverseWeight_measurable _),restrict_withDensity hE]
  exact lintegral_withDensity_eq_lintegral_mul _ ((radialInverseWeight_measurable _).comp measurable_snd) hF

/-- Weighted only by the literal single inverse radius, the averaged
kernel's cap exponent decreases by one. Thus the Newton kernel has
one positive excess power, exactly the inverse-distance majorant. -/
theorem double_radial_inverse_second_kernel_bound (i j:ℕ):
    ∃C>0,∀(a:Euclidean (i+2))(b:Euclidean (j+2))(R:ℝ)(k:ℕ)
      (f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(i+1+j+k))⁻¹)*f (‖z.1‖,‖z.2‖)
          ∂volume.prod (volume.withDensity (radialInverseWeight j)))≤
        ∫⁻ r in Ioi (0:ℝ),∫⁻ t in Ioi (0:ℝ),
          orbitPotentialMajorant (i+1+j) k C R (meridionalDistance ‖a‖ ‖b‖ r t)*f (r,t):=by
  obtain ⟨C,hC,hα⟩:=radialOrbit_growth i
  obtain ⟨D,hD,hβ⟩:=radialInverseOrbit_growth j
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro a b R k f hf
  exact coarea_source_majorant volume (volume.withDensity (radialInverseWeight j))
    (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (radialOrbit i) (radialInverseOrbit j) (fun _=>inferInstance) (fun _=>inferInstance)
    (fun _ hF=>lintegral_double_radialInverse_second hF)
    norm norm continuous_norm.measurable continuous_norm.measurable a b
    (abs_norm_sub_norm_le a) (abs_norm_sub_norm_le b)
    (fun r hr=>radialOrbit_ae_norm _ hr) (fun t ht=>radialInverseOrbit_ae_norm _ ht)
    (i+1) j k hC.le hD.le (fun r hr s hs=>hα a r s hr hs)
    (fun t ht s hs=>hβ b t s ht hs) f hf

theorem signed_radial_inverse_kernel_bound (j:ℕ):
    ∃C>0,∀(a:ℝ)(b:Euclidean (j+2))(R:ℝ)(k:ℕ)
      (f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(j+k))⁻¹)*f (z.1,‖z.2‖)
          ∂volume.prod (volume.withDensity (radialInverseWeight j)))≤
        ∫⁻ r:ℝ,∫⁻ t in Ioi (0:ℝ),
          orbitPotentialMajorant j k C R (meridionalDistance a ‖b‖ r t)*f (r,t):=by
  obtain ⟨C,hC,hβ⟩:=radialInverseOrbit_growth j
  refine ⟨C,hC,?_⟩
  intro a b R k f hf
  have H:=coarea_source_majorant volume (volume.withDensity (radialInverseWeight j))
    Set.univ (Ioi 0) MeasurableSet.univ measurableSet_Ioi
    Measure.dirac (radialInverseOrbit j) (fun _=>inferInstance) (fun _=>inferInstance)
    (fun (_:ℝ×Euclidean (j+2)→ℝ≥0∞) hF=>by simpa using lintegral_signed_radialInverse hF)
    id norm measurable_id continuous_norm.measurable a b
    (fun x=>by simp [Real.norm_eq_abs]) (abs_norm_sub_norm_le b)
    (fun r _=>by simp [ae_dirac_eq]) (fun t ht=>radialInverseOrbit_ae_norm _ ht)
    0 j k (R:=R) zero_le_one hC.le (fun r _ s hs=>signedOrbit_growth a r s hs)
    (fun t ht s hs=>hβ b t s ht hs) f hf
  simpa using H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
