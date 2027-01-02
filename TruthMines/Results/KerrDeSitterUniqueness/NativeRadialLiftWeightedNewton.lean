/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftFlatKernelBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitWeightedCoarea
import Mathlib.Tactic

/-! # Literal inverse source radius in the lifted Newton kernel

One physical inverse radial source coordinate lowers the orbit cap
dimension by one. The actual Euclidean lift bound is therefore the
flat inverse-distance kernel, not a critical logarithmic kernel.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- A literal inverse source radius, not an assumed weighted norm. -/
def HasFlatLiftWeightedNewtonBound {n:ℕ}
    (projection:Euclidean n→Euclidean 2)(p:ℕ)(i:Fin 2)(C:ℝ):Prop:=
  ∀(c:Euclidean n)(r:ℝ)(f:Euclidean 2→ℝ≥0∞),Measurable f→
    (∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^p)⁻¹)*
      ENNReal.ofReal (((projection y) i)⁻¹)*f (projection y))≤
    ENNReal.ofReal C*positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c)

private theorem lintegral_radialInverse_signed {k:ℕ}
    {f:Euclidean (k+2)×ℝ→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂(volume.withDensity (radialInverseWeight k)).prod volume)=
      ∫⁻ r in Ioi (0:ℝ),∫⁻ s:ℝ,∫⁻ x,f x ∂(radialInverseOrbit k r).prod (Measure.dirac s):=by
  rw [lintegral_prod _ hf.aemeasurable]
  have hm:Measurable (fun x:Euclidean (k+2)=>∫⁻ s:ℝ,f (x,s)):=hf.lintegral_prod_right'
  rw [lintegral_radialInverseOrbit hm]
  apply lintegral_congr
  intro r
  rw [lintegral_lintegral_swap (f:=fun x s=>f (x,s)) hf.aemeasurable]
  apply lintegral_congr
  intro s
  rw [lintegral_prod_symm _ hf.aemeasurable,lintegral_dirac]

/-- The weighted cap argument when the first coordinate is radial
and the final coordinate is signed. -/
theorem radial_signed_inverse_kernel_bound (i:ℕ):
    ∃C>0,∀(a:Euclidean (i+2))(b:ℝ)(R:ℝ)(k:ℕ)
      (f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(i+k))⁻¹)*f (‖z.1‖,z.2)
          ∂(volume.withDensity (radialInverseWeight i)).prod volume)≤
        ∫⁻ r in Ioi (0:ℝ),∫⁻ t:ℝ,
          orbitPotentialMajorant i k C R (meridionalDistance ‖a‖ b r t)*f (r,t):=by
  obtain ⟨C,hC,hα⟩:=radialInverseOrbit_growth i
  refine ⟨C,hC,?_⟩
  intro a b R k f hf
  have H:=coarea_source_majorant (volume.withDensity (radialInverseWeight i)) volume
    (Ioi 0) Set.univ measurableSet_Ioi MeasurableSet.univ
    (radialInverseOrbit i) Measure.dirac (fun _=>inferInstance) (fun _=>inferInstance)
    (fun (_:Euclidean (i+2)×ℝ→ℝ≥0∞) hF=>by simpa using lintegral_radialInverse_signed hF)
    norm id continuous_norm.measurable measurable_id a b
    (abs_norm_sub_norm_le a) (fun y=>by simp [Real.norm_eq_abs])
    (fun r hr=>radialInverseOrbit_ae_norm _ hr) (fun t _=>by simp [ae_dirac_eq])
    i 0 k (R:=R) hC.le zero_le_one (fun r hr s hs=>hα a r s hr hs)
    (fun t _ s hs=>signedOrbit_growth b t s hs) f hf
  simpa using H

private theorem radialInverse_product_first_lintegral_eq {B:Type*}[MeasurableSpace B]
    (ν:Measure B)[SFinite ν](i:ℕ)
    {E:Set (Euclidean (i+2)×B)}(hE:MeasurableSet E)
    {F:Euclidean (i+2)×B→ℝ≥0∞}(hF:Measurable F):
    (∫⁻ z in E,F z ∂(volume.withDensity (radialInverseWeight i)).prod ν)=
      ∫⁻ z in E,radialInverseWeight i z.1*F z ∂volume.prod ν:=by
  rw [prod_withDensity_left (radialInverseWeight_measurable _),restrict_withDensity hE]
  exact lintegral_withDensity_eq_lintegral_mul _ ((radialInverseWeight_measurable _).comp measurable_fst) hF

private theorem weighted_flat_lift_bound {n:ℕ}{A B:Type*}
    [NormedAddCommGroup A][NormedAddCommGroup B][MeasurableSpace A][MeasurableSpace B]
    [BorelSpace A][BorelSpace B][SecondCountableTopology A][SecondCountableTopology B]
    (μ μw:Measure A)(ν νw:Measure B)(I J:Set ℝ)(split:Euclidean n→A×B)
    (hmp:MeasurePreserving split volume (μ.prod ν))
    (hD:∀x y,orbitProductDistance (split x).1 (split x).2 (split y)=‖x-y‖)
    (u:A→ℝ)(v:B→ℝ)(hu:Measurable u)(hv:Measurable v)
    (i:Fin 2)(m:ℕ){C:ℝ}(hC:0<C)
    (hWeight:∀(E:Set (A×B)),MeasurableSet E→∀(F:A×B→ℝ≥0∞),Measurable F→
      (∫⁻ z in E,F z ∂μw.prod νw)=∫⁻ z in E,
        ENNReal.ofReal (((microscopicEuclidean (u z.1,v z.2)) i)⁻¹)*F z ∂μ.prod ν)
    (hCo:∀(a:A)(b:B)(R:ℝ)(f:ℝ×ℝ→ℝ≥0∞),Measurable f→
      (∫⁻ z in {z|orbitProductDistance a b z<R},
        ENNReal.ofReal ((orbitProductDistance a b z^(m+1))⁻¹)*f (u z.1,v z.2) ∂μw.prod νw)≤
       ∫⁻ r in I,∫⁻ t in J,orbitPotentialMajorant m 1 C R (meridionalDistance (u a) (v b) r t)*f (r,t)):
    HasFlatLiftWeightedNewtonBound (fun z=>microscopicEuclidean (u (split z).1,v (split z).2))
      (m+1) i (C*(2+m)):=by
  intro c r f hf
  let fW:=fun z:Euclidean 2=>ENNReal.ofReal ((z i)⁻¹)*f z
  have hfW:Measurable fW:=((EuclideanSpace.proj i).continuous.measurable.inv.ennreal_ofReal).mul hf
  let P:=orbitProductDistance (split c).1 (split c).2
  let E:Set (A×B):={z|P z<r}
  let F:=fun z:A×B=>ENNReal.ofReal ((P z^(m+1))⁻¹)*f (microscopicEuclidean (u z.1,v z.2))
  have hE:MeasurableSet E:=measurableSet_lt (orbitProductDistance_continuous _ _).measurable measurable_const
  have hF:Measurable F:=((Measurable.inv (Measurable.pow_const
    (orbitProductDistance_continuous _ _).measurable _)).ennreal_ofReal).mul
    (hf.comp (microscopicMeasureEquiv.measurable.comp ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd))))
  have hfm:Measurable (fun t:ℝ×ℝ=>f (microscopicEuclidean t)):=hf.comp microscopicMeasureEquiv.measurable
  have H0:=euclidean_block_kernel_lintegral μ ν split hmp hD hu hv c r (m+1) hfW
  have H1:(∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^(m+1))⁻¹)*
      ENNReal.ofReal (((microscopicEuclidean (u (split y).1,v (split y).2)) i)⁻¹)*
      f (microscopicEuclidean (u (split y).1,v (split y).2)))=∫⁻ z in E,F z ∂μw.prod νw:=by
    rw [hWeight E hE F hF]
    have H2:(∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^(m+1))⁻¹)*
        ENNReal.ofReal (((microscopicEuclidean (u (split y).1,v (split y).2)) i)⁻¹)*
        f (microscopicEuclidean (u (split y).1,v (split y).2)))=
        ∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^(m+1))⁻¹)*
        fW (microscopicEuclidean (u (split y).1,v (split y).2)):=by
      apply lintegral_congr
      intro y;dsimp[fW];rw [mul_assoc]
    rw [H2,H0]
    apply lintegral_congr
    intro z
    dsimp [P,F,fW]
    ac_rfl
  rw [H1]
  refine (hCo (split c).1 (split c).2 r _ hfm).trans ?_
  refine ((setLIntegral_le_lintegral _ _).trans (lintegral_mono
    (fun r=>setLIntegral_le_lintegral _ _))).trans ?_
  exact orbitPotentialMajorant_inverse_convolution m hC.le (u (split c).1) (v (split c).2) hf

theorem doubleRadialFlatProjection_weightedNewton_second (i j:ℕ):
    ∃C>0,HasFlatLiftWeightedNewtonBound (doubleRadialFlatProjection i j)
      (i+1+j+1) 1 C:=by
  obtain ⟨C,hC,H⟩:=double_radial_inverse_second_kernel_bound i j
  refine ⟨C*(2+(i+1+j:ℕ)),by positivity,?_⟩
  apply weighted_flat_lift_bound volume volume volume (volume.withDensity (radialInverseWeight j))
    (Ioi 0) (Ioi 0) (euclideanTwoBlockSplit (i+2) (j+2)) (euclideanTwoBlockSplit_measurePreserving _ _)
    (euclideanTwoBlockSplit_distance _ _) norm norm continuous_norm.measurable continuous_norm.measurable
    (1:Fin 2) (i+1+j) hC
  · intro E hE F hF
    exact radialInverse_product_lintegral_eq volume j hE hF
  · intro a b R f hf
    exact H a b R 1 f hf

theorem radialSignedFlatProjection_weightedNewton_first (i:ℕ):
    ∃C>0,HasFlatLiftWeightedNewtonBound (radialSignedFlatProjection i)
      (i+1) 0 C:=by
  obtain ⟨C,hC,H⟩:=radial_signed_inverse_kernel_bound i
  refine ⟨C*(2+i),by positivity,?_⟩
  apply weighted_flat_lift_bound volume (volume.withDensity (radialInverseWeight i)) volume volume
    (Ioi 0) univ (euclideanRadialSignedSplit (i+2)) (euclideanRadialSignedSplit_measurePreserving _)
    (euclideanRadialSignedSplit_distance _) norm id continuous_norm.measurable measurable_id
    (0:Fin 2) i hC
  · intro E hE F hF
    exact radialInverse_product_first_lintegral_eq volume i hE hF
  · intro a b R f hf
    simpa only [id_eq,Measure.restrict_univ] using H a b R 1 f hf

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
