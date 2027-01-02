/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowSigmaConditional
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalExpThree
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalExpThree
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import Mathlib.Tactic

/-! # Physical reflection transfer for a clipped unit window

A disk crossing either physical horizon is split into three measurable
parts. The principal part is transferred by its affine chart; the two
outside parts are transferred by the genuine longitudinal reflections.
Every image lies in the same clipped physical collar rectangle.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem reflected_piece_integral {U P:Set E₂}
    {F f:E₂→ℝ} (hF:∀z,0≤F z)(hI:IntegrableOn F P)
    (hU:MeasurableSet U)(H:E₂→E₂)(hpres:MeasurePreserving H volume volume)
    (hemb:MeasurableEmbedding H)(hsub:U⊆H ⁻¹' P)(he:EqOn (F∘H) f U):
    (∫z in U,f z)≤∫z in P,F z:=by
  have hi:IntegrableOn (F∘H) (H ⁻¹' P):=
    (hpres.integrableOn_comp_preimage hemb).mpr hI
  rw [←setIntegral_congr_fun hU he]
  calc
    _≤∫z in H ⁻¹' P,(F∘H) z:=
      setIntegral_mono_set hi (Eventually.of_forall fun z=>hF (H z)) hsub.eventuallySubset
    _=∫z in P,F z:=by
      change (∫z in H ⁻¹' P,F (H z))=_
      rw [←hemb.setIntegral_map F P,hpres.map_eq]

/-- The literal reflected half-disk integral is bounded by three
copies of its clipped physical rectangle integral. No period count,
modulus ceiling or regularity of the fields is assumed. -/
theorem physicalHalfDisk_reflected_integral_le {L R δ c:ℝ}
    (_hR:0<R)(hRL:R≤L)(hδ:R≤δ)(hc:c∈Icc 0 L)
    (north:Bool)(F:E₂→ℝ)(hFc:Continuous F)(hF:∀z,0≤F z)
    (hl:∀z,F (horizonAffine 0 0 true z)=F z)
    (hr:∀z,F (horizonAffine (2*L) 0 true z)=F z):
    let D:=flatUpperHalfDisk R
    let A:=nativeOpenAxisAffine north c
    let P:=nativeOpenAxisPhysicalPackedRect north δ (max (c-R) 0) (min (c+R) L)
    IntegrableOn (F∘A) D ∧ (∫z in D,F (A z))≤3*(∫z in P,F z):=by
  intro D A P
  let U:=D∩{z:E₂|0≤c+z 0∧c+z 0≤L}
  let V:=D∩{z:E₂|c+z 0<0}
  let W:=D∩{z:E₂|L<c+z 0}
  have Fcont:Continuous (F∘A):=hFc.comp (polarAffine_smooth _ _ _).continuous
  have hI:IntegrableOn (F∘A) D:=
    (Fcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      (fun _ hz=>ball_subset_closedBall hz.1)
  have hD:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hx:Continuous (fun z:E₂=>c+z 0):=
    continuous_const.add (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous
  have hU:MeasurableSet U:=hD.inter ((measurableSet_le continuous_const.measurable hx.measurable).inter
    (measurableSet_le hx.measurable continuous_const.measurable))
  have hV:MeasurableSet V:=hD.inter (measurableSet_lt hx.measurable continuous_const.measurable)
  have hW:MeasurableSet W:=hD.inter (measurableSet_lt continuous_const.measurable hx.measurable)
  have hIU:IntegrableOn (F∘A) U:=hI.mono_set inter_subset_left
  have hIV:IntegrableOn (F∘A) V:=hI.mono_set inter_subset_left
  have hIW:IntegrableOn (F∘A) W:=hI.mono_set inter_subset_left
  have hIP:IntegrableOn F P:=hFc.continuousOn.integrableOn_compact
    (axisPackedRect_compact _ _ _ _)
  have hA:MeasurePreserving A volume volume:=polarAffine_preserving _ _ _
  have hAe:MeasurableEmbedding A:=(polarAffineEquiv _ _ _).measurableEmbedding
  let H₀:=horizonAffine 0 0 true
  let H₁:=horizonAffine (2*L) 0 true
  have h₀:MeasurePreserving H₀ volume volume:=horizonAffine_preserving _ _ _
  have h₁:MeasurePreserving H₁ volume volume:=horizonAffine_preserving _ _ _
  have h₀e:MeasurableEmbedding H₀:=(horizonAffineEquiv _ _ _).measurableEmbedding
  have h₁e:MeasurableEmbedding H₁:=(horizonAffineEquiv _ _ _).measurableEmbedding
  have coord(z:E₂):(A z) 0=c+z 0∧(A z) 1=(if north then z 1 else Real.pi-z 1):=by
    change (nativeOpenAxisAffine north c z) 0=c+z 0∧
      (nativeOpenAxisAffine north c z) 1=(if north then z 1 else Real.pi-z 1)
    unfold nativeOpenAxisAffine
    have E:=polarAffine_coords c (if north then 0 else Real.pi) (!north) z
    cases north <;> simp_all [sub_eq_add_neg]
  have bounds(z:E₂)(hz:z∈D): -R≤z 0∧z 0≤R∧0≤z 1∧z 1≤δ:=by
    have hn:‖z‖<R:=mem_ball_zero_iff.mp hz.1
    have e(i:Fin 2):|z i|≤‖z‖:=by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    obtain ⟨l,u⟩:=abs_le.mp ((e 0).trans hn.le)
    exact ⟨l,u,hz.2.le,(le_abs_self _).trans ((e 1).trans (hn.le.trans hδ))⟩
  have memP(z:E₂)(h0:max (c-R) 0≤z 0)(h1:z 0≤min (c+R) L)
      {y:ℝ}(hy0:0≤y)(hy1:y≤δ)(hy:z 1=(if north then y else Real.pi-y)):z∈P:=by
    change (max (c-R) 0≤z 0∧z 0≤min (c+R) L)∧
      z 1∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)
    refine ⟨⟨h0,h1⟩,?_⟩
    rw [hy]
    cases north <;> simp only [Bool.false_eq_true,ite_false,ite_true,relativeAxisCollarLower,
      relativeAxisCollarUpper,mem_Icc] <;> constructor <;> linarith
  have subU:U⊆A ⁻¹' P:=by
    intro z hz
    obtain ⟨l,u,y0,y1⟩:=bounds z hz.1
    obtain ⟨x0,x1⟩:=hz.2
    change A z∈P
    apply memP _ (y:=z 1)
    · rw [(coord z).1];exact max_le (by linarith) x0
    · rw [(coord z).1];exact le_min (by linarith) x1
    · exact y0
    · exact y1
    · exact (coord z).2
  have subV:V⊆(H₀∘A) ⁻¹' P:=by
    intro z hz
    obtain ⟨l,u,y0,y1⟩:=bounds z hz.1
    have neg:c+z 0<0:=hz.2
    have hx₀:H₀ (A z) 0= -(c+z 0):=by
      rw [show H₀ (A z) 0=0+ -(A z) 0 from (horizonAffine_coords _ _ _ _).1,
        zero_add,(coord z).1]
    have hy₀:H₀ (A z) 1=(A z) 1:=by
      simpa [H₀] using (horizonAffine_coords 0 0 true (A z)).2
    change H₀ (A z)∈P
    apply memP _ (y:=z 1)
    · rw [hx₀];exact max_le (by linarith [hc.1]) (by linarith)
    · rw [hx₀];exact le_min (by linarith [hc.1]) (by linarith [hc.1])
    · exact y0
    · exact y1
    · rw [hy₀,(coord z).2]
  have subW:W⊆(H₁∘A) ⁻¹' P:=by
    intro z hz
    obtain ⟨l,u,y0,y1⟩:=bounds z hz.1
    have pos:L<c+z 0:=hz.2
    have hx₁:H₁ (A z) 0=2*L-(c+z 0):=by
      rw [show H₁ (A z) 0=2*L+ -(A z) 0 from (horizonAffine_coords _ _ _ _).1,
        (coord z).1]
      ring
    have hy₁:H₁ (A z) 1=(A z) 1:=by
      simpa [H₁] using (horizonAffine_coords (2*L) 0 true (A z)).2
    change H₁ (A z)∈P
    apply memP _ (y:=z 1)
    · rw [hx₁];exact max_le (by linarith [hc.2]) (by linarith [hc.2])
    · rw [hx₁];exact le_min (by linarith) (by linarith)
    · exact y0
    · exact y1
    · rw [hy₁,(coord z).2]
  have bu:=reflected_piece_integral hF hIP hU A hA hAe subU (fun _ _=>rfl)
  have bv:=reflected_piece_integral hF hIP hV (H₀∘A) (h₀.comp hA) (h₀e.comp hAe) subV
    (f:=F∘A) (fun z _=>hl (A z))
  have bw:=reflected_piece_integral hF hIP hW (H₁∘A) (h₁.comp hA) (h₁e.comp hAe) subW
    (f:=F∘A) (fun z _=>hr (A z))
  have he:D=(U∪V)∪W:=by
    ext z
    change z∈D ↔ ((z∈D∧0≤c+z 0∧c+z 0≤L)∨(z∈D∧c+z 0<0))∨(z∈D∧L<c+z 0)
    constructor
    · intro hz
      by_cases h:c+z 0<0
      · exact Or.inl (Or.inr ⟨hz,h⟩)
      · by_cases hh:L<c+z 0
        · exact Or.inr ⟨hz,hh⟩
        · exact Or.inl (Or.inl ⟨hz,le_of_not_gt h,le_of_not_gt hh⟩)
    · tauto
  obtain ⟨hUV,bUV⟩:=nonneg_integral_union_bound hU hV hIU hIV (fun z=>hF (A z))
  obtain ⟨_,bb⟩:=nonneg_integral_union_bound (hU.union hV) hW hUV hIW (fun z=>hF (A z))
  refine ⟨hI,?_⟩
  change (∫z in D,(F∘A) z)≤_
  rw [he]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
