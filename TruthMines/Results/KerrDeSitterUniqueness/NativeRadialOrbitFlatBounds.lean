/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitPotential
import Mathlib.Tactic

/-! # Flat two-coordinate convolution majorants

Combines the exact polar coarea identity, product-orbit separation,
and the logarithmic/inverse-power estimates. The signed-coordinate
cases use Dirac disintegration, not a radial Jacobian.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- The coarea-to-convolution argument, with actual measured angular
families. Its hypotheses below are discharged by the genuine Euclidean
polar decomposition (or the signed one-dimensional disintegration). -/
theorem coarea_source_majorant {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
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
    (m n k:ℕ){C D R:ℝ}(hC:0≤C)(hD:0≤D)
    (hμ:∀r∈I,∀s>0,α r {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀t∈J,∀s>0,β t {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (f:ℝ×ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ z in {z|orbitProductDistance a b z<R},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n+k))⁻¹)*f (u z.1,v z.2) ∂μ.prod ν)≤
      ∫⁻ r in I,∫⁻ t in J,
        orbitPotentialMajorant (m+n) k (C*D) R (meridionalDistance (u a) (v b) r t)*f (r,t):=by
  let P:=orbitProductDistance a b
  let E:Set (A×B):={z|P z<R}
  let F:=fun z=>ENNReal.ofReal ((P z^(m+n+k))⁻¹)*f (u z.1,v z.2)
  have hEm:MeasurableSet E:=measurableSet_lt (orbitProductDistance_continuous a b).measurable measurable_const
  have hFm:Measurable F:=by
    unfold F
    exact ((Measurable.inv (Measurable.pow_const (orbitProductDistance_continuous a b).measurable _)).ennreal_ofReal).mul
      (hf.comp ((hum.comp measurable_fst).prodMk (hvm.comp measurable_snd)))
  change (∫⁻ z in E,F z ∂μ.prod ν)≤_
  rw [←lintegral_indicator hEm,hCo _ (hFm.indicator hEm)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hI] with r hr
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hJ] with t ht
  have :=hα r
  have :=hβ t
  rw [lintegral_indicator hEm]
  exact product_orbit_source_majorant (α r) (β t) u v hum hvm a b r t hu hv
    (hur r hr) (hvt t ht) m n k hC hD (hμ r hr) (hν t ht) f

/-- Unweighted Green/gradient power integration over two actual positive
radial blocks. The two-dimensional majorant has no source Jacobian. -/
theorem double_radial_flat_kernel_bound (i j:ℕ):
    ∃C>0,∀(a:Euclidean (i+2))(b:Euclidean (j+2))(R:ℝ)(k:ℕ)
      (f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(i+1+(j+1)+k))⁻¹)*f (‖z.1‖,‖z.2‖)
          ∂volume.prod volume)≤
        ∫⁻ r in Ioi (0:ℝ),∫⁻ t in Ioi (0:ℝ),
          orbitPotentialMajorant (i+1+(j+1)) k C R (meridionalDistance ‖a‖ ‖b‖ r t)*f (r,t):=by
  obtain ⟨C,hC,hα⟩:=radialOrbit_growth i
  obtain ⟨D,hD,hβ⟩:=radialOrbit_growth j
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro a b R k f hf
  exact coarea_source_majorant volume volume (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (radialOrbit i) (radialOrbit j) (fun _=>inferInstance) (fun _=>inferInstance)
    (fun _ hF=>lintegral_double_radialOrbit hF)
    norm norm continuous_norm.measurable continuous_norm.measurable a b
    (abs_norm_sub_norm_le a) (abs_norm_sub_norm_le b)
    (fun r hr=>radialOrbit_ae_norm _ hr) (fun t ht=>radialOrbit_ae_norm _ ht)
    (i+1) (j+1) k hC.le hD.le (fun r hr s hs=>hα a r s hr hs)
    (fun t ht s hs=>hβ b t s ht hs) f hf

/-- A literal signed first coordinate and a radial final block. -/
theorem signed_radial_flat_kernel_bound (j:ℕ):
    ∃C>0,∀(a:ℝ)(b:Euclidean (j+2))(R:ℝ)(k:ℕ)
      (f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(j+1+k))⁻¹)*f (z.1,‖z.2‖)
          ∂volume.prod volume)≤
        ∫⁻ r:ℝ,∫⁻ t in Ioi (0:ℝ),
          orbitPotentialMajorant (j+1) k C R (meridionalDistance a ‖b‖ r t)*f (r,t):=by
  obtain ⟨C,hC,hβ⟩:=radialOrbit_growth j
  refine ⟨C,hC,?_⟩
  intro a b R k f hf
  have H:=coarea_source_majorant volume volume Set.univ (Ioi 0) MeasurableSet.univ measurableSet_Ioi
    Measure.dirac (radialOrbit j) (fun _=>inferInstance) (fun _=>inferInstance)
    (fun (_:ℝ×Euclidean (j+2)→ℝ≥0∞) hF=>by simpa using lintegral_signed_radialOrbit hF)
    id norm measurable_id continuous_norm.measurable a b
    (fun x=>by simp [Real.norm_eq_abs]) (abs_norm_sub_norm_le b)
    (fun r _=>by simp [ae_dirac_eq]) (fun t ht=>radialOrbit_ae_norm _ ht)
    0 (j+1) k (R:=R) zero_le_one hC.le (fun r _ s hs=>signedOrbit_growth a r s hs)
    (fun t ht s hs=>hβ b t s ht hs) f hf
  simpa using H

/-- A radial first coordinate and a literal signed final coordinate. -/
theorem radial_signed_flat_kernel_bound (i:ℕ):
    ∃C>0,∀(a:Euclidean (i+2))(b:ℝ)(R:ℝ)(k:ℕ)
      (f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(i+1+k))⁻¹)*f (‖z.1‖,z.2)
          ∂volume.prod volume)≤
        ∫⁻ r in Ioi (0:ℝ),∫⁻ t:ℝ,
          orbitPotentialMajorant (i+1) k C R (meridionalDistance ‖a‖ b r t)*f (r,t):=by
  obtain ⟨C,hC,hα⟩:=radialOrbit_growth i
  refine ⟨C,hC,?_⟩
  intro a b R k f hf
  have H:=coarea_source_majorant volume volume (Ioi 0) Set.univ measurableSet_Ioi MeasurableSet.univ
    (radialOrbit i) Measure.dirac (fun _=>inferInstance) (fun _=>inferInstance)
    (fun (_:Euclidean (i+2)×ℝ→ℝ≥0∞) hF=>by simpa using lintegral_radialOrbit_signed hF)
    norm id continuous_norm.measurable measurable_id a b
    (abs_norm_sub_norm_le a) (fun y=>by simp [Real.norm_eq_abs])
    (fun r hr=>radialOrbit_ae_norm _ hr) (fun t _=>by simp [ae_dirac_eq])
    (i+1) 0 k (R:=R) hC.le zero_le_one (fun r hr s hs=>hα a r s hr hs)
    (fun t _ s hs=>signedOrbit_growth b t s hs) f hf
  simpa using H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
