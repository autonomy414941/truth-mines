/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialWeak
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialWeak
import Mathlib.Tactic

/-! # Actual finite moments of the radial static edge source

The same cylinder already supplied by the weak regular-field
reduction has actual finite moments of its inhomogeneous source,
provided the true planar static potential has its known finite
moments. No improvement of regularity is inferred. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Higher forcing moments on the very same actual radial cylinder.
The bounded Holder coefficient is precisely that obtained from
the signed density in the regular-field weak equation. -/
theorem cornerStatic_radial_force_moments (v σ:E₂→ℝ)
    {Λ Dstar c C r:ℝ}(hc:0<c)(hC:0≤C)(hr:0<r)(hrπ:r≤Real.pi/4)
    (hσ:ContinuousOn σ (nativeCornerStrip 0 (Real.pi/2)))
    (hQInt:∀k:ℝ,0<k→∀a b:ℝ,a<b→IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (t0:ℝ)(upper:Bool){H:ℝ≥0}
    (hB:∀z∈radialOpenCylinder r (-r) r,
      4*c/Real.pi≤lift3 (staticEdgeCoefficient v t0 upper) z∧
      lift3 (staticEdgeCoefficient v t0 upper) z≤2*C)
    (hHold:HolderOnWith H (1/3:ℝ≥0) (lift3 (staticEdgeCoefficient v t0 upper))
      (radialOpenCylinder r (-r) r)):
    let E:=staticEdgeOrbitChart t0 upper
    let Q:=cornerStaticPotential Λ Dstar σ∘E
    let g:=staticEdgeCoefficient v t0 upper
    let F:=lift3 (fun w=>g w*Q w/2)
    let Z:=radialOpenCylinder r (-r) r
    ∀k:ℝ,0<k→ IntegrableOn (fun z=>|F z|^k) Z∧
      MemLp F (ENNReal.ofReal k) (volume.restrict Z):=by
  intro E Q g F Z k hk
  let V:=Ioo (0:ℝ) r×ˢ Ioo (-r) r
  let K:=Icc (0:ℝ) r×ˢ Icc (-r) r
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let Pot:=cornerStaticPotential Λ Dstar σ
  let Zpos:=radialOpenCylinderOffAxis r (-r) r
  have hEsub:MapsTo E V U:=by
    intro w hw
    change staticEdgeOrbitChart t0 upper w∈U
    rw [staticEdgeOrbitChart_coords]
    change 0<(if upper then Real.pi/2-w.1 else w.1)∧(if upper then Real.pi/2-w.1 else w.1)<Real.pi/2
    cases upper
    · change 0<w.1∧w.1<Real.pi/2
      exact ⟨hw.1.1,by linarith [hw.1.2,Real.pi_pos]⟩
    · change 0<Real.pi/2-w.1∧Real.pi/2-w.1<Real.pi/2
      exact ⟨by linarith [hw.1.2,Real.pi_pos],by linarith [hw.1.1]⟩
  have hPot:ContinuousOn Pot U:=continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hσ))
  have hQ:ContinuousOn Q V:=hPot.comp
    (staticEdgeOrbitChart_smooth t0 upper).continuous.continuousOn hEsub
  have hW:Continuous (fun x:ℝ=>|x|^k):=continuous_iff_continuousAt.mpr fun x=>
    (Real.continuousAt_rpow_const _ _ (Or.inr hk.le)).comp continuous_abs.continuousAt
  have hQI:IntegrableOn (fun w=>|Q w|^k) K:=by
    change IntegrableOn ((fun z:E₂=>|Pot z|^k)∘staticEdgeOrbitChart t0 upper) (Icc 0 r×ˢ Icc (-r) r)
    apply staticEdge_integrableOn hr hrπ
    apply (hQInt k hk (t0-r) (t0+r) (by linarith)).mono_set
    intro z hz
    refine ⟨hz.1,?_⟩
    cases upper
    · change z 1∈Icc 0 (Real.pi/2)
      have A:z 1∈Icc 0 (Real.pi/4):=hz.2
      exact ⟨A.1,by linarith [A.2,Real.pi_pos]⟩
    · change z 1∈Icc 0 (Real.pi/2)
      have A:z 1∈Icc (Real.pi/4) (Real.pi/2):=hz.2
      exact ⟨by linarith [A.1,Real.pi_pos],A.2⟩
  have hLI:=radialLift3_halfRect_integrable hr (hW.comp_continuousOn hQ)
    (fun w=>Real.rpow_nonneg (abs_nonneg (Q w)) _) hQI
  have hQ3I:IntegrableOn (fun z=>|lift3 Q z|^k) Z:=hLI.1
  have hrad:MapsTo radialPoint Zpos V:=by
    intro z hz
    exact ⟨⟨norm_pos_iff.mpr hz.2,hz.1.1⟩,hz.1.2⟩
  have hQ3:ContinuousOn (lift3 Q) Zpos:=hQ.comp radialPoint_continuous.continuousOn hrad
  have hZ:MeasurableSet Z:=(radialOpenCylinder_open _ _ _).measurableSet
  have hQm:AEStronglyMeasurable (lift3 Q) (volume.restrict Z):=by
    rw [show Z=radialOpenCylinder r (-r) r from rfl,radialOpenCylinder_restrict_off_axis]
    exact hQ3.aestronglyMeasurable (radialOpenCylinderOffAxis_open _ _ _).measurableSet
  have hg:HolderOnWith H (1/3:ℝ≥0) (lift3 g) Z:=hHold
  have hgm:AEStronglyMeasurable (lift3 g) (volume.restrict Z):=(hg.continuousOn (by norm_num)).aestronglyMeasurable hZ
  have hFm:AEStronglyMeasurable F (volume.restrict Z):=by
    have EF:F=(lift3 g*lift3 Q)*(fun _:E₃=>(2:ℝ)⁻¹):=by
      funext z
      change g (radialPoint z)*Q (radialPoint z)/2=(g (radialPoint z)*Q (radialPoint z))*(2:ℝ)⁻¹
      rw [div_eq_mul_inv]
    rw [EF]
    exact (hgm.mul hQm).mul aestronglyMeasurable_const
  have hFI:IntegrableOn (fun z=>|F z|^k) Z:=by
    apply (hQ3I.const_mul (C^k)).mono'
    · exact hW.comp_aestronglyMeasurable hFm
    · filter_upwards [ae_restrict_mem hZ] with z hz
      have hb:=hB z hz
      have hg0:0≤lift3 g z:=le_trans (by positivity) hb.1
      have hFabs:|F z|≤C*|lift3 Q z|:=by
        change |lift3 g z*lift3 Q z/2|≤C*|lift3 Q z|
        rw [abs_div,abs_mul,abs_of_nonneg hg0,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        nlinarith [mul_le_mul_of_nonneg_right hb.2 (abs_nonneg (lift3 Q z))]
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc
        _≤(C*|lift3 Q z|)^k:=Real.rpow_le_rpow (abs_nonneg _) hFabs hk.le
        _=C^k*|lift3 Q z|^k:=Real.mul_rpow hC (abs_nonneg _)
  refine ⟨hFI,?_⟩
  apply (integrable_norm_rpow_iff hFm (by simp [hk]) ENNReal.ofReal_ne_top).mp
  simpa [IntegrableOn,Real.norm_eq_abs,ENNReal.toReal_ofReal hk.le] using hFI

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
