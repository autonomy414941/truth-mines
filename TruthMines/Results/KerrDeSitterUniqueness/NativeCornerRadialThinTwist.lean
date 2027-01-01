/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialThinCylinder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerThinTwistStrip
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReferenceGeometry
import Mathlib.Tactic

/-! # Actual thin-cylinder bound for the native twist square

The two-dimensional unweighted strip estimate transfers to the
genuine three-dimensional lower-edge chart with one additional
factor of the normal thickness. The same normal-first coordinate
map is used in the weighted divergence equation.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCornerB_measurable (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    Measurable (logCornerB S T left north r0):=by
  have hW:Measurable (nativeRegularFields S T).W:=(nativeRegularFields S T).W_smooth.continuous.measurable
  have hv:Measurable S.v₀:=S.v₀_smooth.continuous.measurable
  have hb:Measurable (nativeAxisNormalizedTwist S T north):=by
    unfold nativeAxisNormalizedTwist
    fun_prop
  exact hb.comp (logCornerMap_smooth S.μ left north r0).continuous.measurable

theorem cornerEdgeTwistSquare3_apply (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t:ℝ)(z:E₃):
    cornerEdgeTwistSquare3 S T left north upper r0 t z=
      (logCornerB S T left north r0
        (t+z 2,cornerNormalOffset upper+cornerNormalSign upper*‖radialProj z‖))^2:=by
  unfold cornerEdgeTwistSquare3 lift3 cornerEdgeTwistSquareProfile
  rw [cornerEdgeOrbit_apply]
  rfl

/-- Genuine three-dimensional twist-square integral on any shorter
thin cylinder. Its volume is proportional to the square of the
thickness, whereas this integral is cubic in the thickness. -/
theorem nativeCorner_thin_radial_twist_uniform {r0 δ B d Mmax:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax→
      ∀{ε a b:ℝ},0<ε→ε≤Real.pi/3→ -1≤a→b≤1→
      let u:=cornerEdgeTwistSquare3 S T left north false r0 t
      let K:=radialThinCylinder ε a b
      IntegrableOn u K ∧ (∫z in K,u z)≤Real.pi*N*ε^3:=by
  obtain ⟨tmin,htmin,N,hN,H⟩:=nativeCorner_thin_twist_strip_uniform hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨tmin,htmin,N,hN,?_⟩
  intro S T left north t ht hrx hb hM ε a b hε hε' ha hb' u K
  let D:=radialThinStrip ε a b
  let E:=cornerPackedRect (-1) 1 0 ε
  let e:=cornerNormalPlaneEquiv false
  let q:=fun z:E₂=>(logCornerB S T left north r0 (cornerShiftEquiv t z))^2
  let f:=q∘e
  have hm:Measurable q:=((logCornerB_measurable S T left north r0).comp
    (cornerShiftEquiv t).measurable).pow_const 2
  have hf:Measurable f:=hm.comp e.measurable
  have h0:∀z,0≤f z:=fun _=>sq_nonneg _
  have hsub:D⊆e⁻¹'E:=by
    intro z hz
    have hC:=cornerNormalPlane_coords false z
    change e z 0∈Icc (-1:ℝ) 1 ∧ e z 1∈Icc 0 ε
    change z 0∈Ico 0 ε ∧ z 1∈Icc a b at hz
    rw [hC.1,hC.2]
    simp only [cornerNormalOffset,cornerNormalSign,Bool.false_eq_true,ite_false,one_mul,zero_add]
    exact ⟨⟨ha.trans hz.2.1,hz.2.2.trans hb'⟩,⟨hz.1.1,hz.1.2.le⟩⟩
  have he:=cornerNormalPlaneEquiv_preserving false
  have hq:=H S T left north t ht hrx hb hM ε ⟨hε.le,hε'⟩
  have hfull:IntegrableOn f (e⁻¹'E):=(he.integrableOn_comp_preimage e.measurableEmbedding).mpr hq.1
  have hfi:IntegrableOn f D:=hfull.mono_set hsub
  have hmass:(∫z in D,f z)≤(ε^2/2)*N:=by
    calc
      _≤∫z in e⁻¹'E,f z:=setIntegral_mono_set hfull (Eventually.of_forall h0) hsub.eventuallySubset
      _=∫z in E,q z:=he.setIntegral_preimage_emb e.measurableEmbedding q E
      _≤_:=hq.2
  have HL:=radialThinCylinder_integral_le hε hf h0 hfi
  have hu:∀z:E₃,f (radialFlatPoint3 z)=u z:=by
    intro z
    have hC:=cornerNormalPlane_coords false (radialFlatPoint3 z)
    change (logCornerB S T left north r0 (cornerShiftEquiv t (e (radialFlatPoint3 z))))^2=_
    rw [cornerShiftEquiv_apply,hC.1,hC.2]
    change _ = cornerEdgeTwistSquare3 S T left north false r0 t z
    rw [cornerEdgeTwistSquare3_apply]
    rfl
  have heq:(fun z=>f (radialFlatPoint3 z))=u:=funext hu
  rw [heq] at HL
  refine ⟨HL.1,HL.2.trans ?_⟩
  calc
    _≤2*Real.pi*ε*((ε^2/2)*N):=mul_le_mul_of_nonneg_left hmass (by positivity)
    _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
