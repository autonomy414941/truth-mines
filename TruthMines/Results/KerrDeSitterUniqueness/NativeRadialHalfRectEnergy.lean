/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOffAxisCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialThinCylinder
import Mathlib.Tactic

/-! # Actual local radial lift of half-rectangle moments

The existing cylindrical polar Haar bound with factor 2πr applies
to the locally smooth measurable representative extended by zero.
The radial axis has measure zero in the true three-dimensional
cylinder. The value and off-axis gradient squared integrabilities
are consequently ordinary integrabilities on that actual cylinder;
nothing here asserts a derivative or weak derivative across the axis. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The true open cylinder, including the line of zero radius. -/
def radialOpenCylinder (r a b:ℝ):Set E₃:=
  {z|‖radialProj z‖<r ∧ z 2∈Ioo a b}

theorem radialOpenCylinder_open (r a b:ℝ):IsOpen (radialOpenCylinder r a b):=
  (isOpen_Iio.prod isOpen_Ioo).preimage radialPoint_continuous

/-- The radial axis is null for ordinary Euclidean three-dimensional
volume, by the actual measure-preserving split. -/
theorem radialProj_ae_ne_zero : ∀ᵐ z:E₃ ∂volume,radialProj z≠0:=by
  rw [ae_iff]
  simp only [not_not]
  have E:{z:E₃|radialProj z=0}=
      radialSplit ⁻¹' (({0}:Set E₂)×ˢ (univ:Set ℝ)):=by
    ext z
    simp [radialSplit]
  rw [E,radialSplit_measurePreserving.measure_preimage
    ((measurableSet_singleton (0:E₂)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod,measure_singleton,zero_mul]

/-- Integral transfer using the true circular radial factor, even
when the planar function has no regularity at the collapsed edge.
The zero-radius line contributes no volume. -/
theorem radialLift3_halfRect_integrable {r a b:ℝ}(hr:0<r)
    {f:OrbitPlane→ℝ}
    (hf:ContinuousOn f (Ioo 0 r×ˢ Ioo a b))
    (hf0:∀p,0≤f p)
    (hI:IntegrableOn f (Icc 0 r×ˢ Icc a b)):
    IntegrableOn (lift3 f) (radialOpenCylinder r a b)∧
      (∫z in radialOpenCylinder r a b,lift3 f z)≤
        2*Real.pi*r*(∫p in Icc 0 r×ˢ Icc a b,f p):=by
  classical
  let V:=Ioo (0:ℝ) r×ˢ Ioo a b
  let C:=Icc (0:ℝ) r×ˢ Icc a b
  let Z:=radialOpenCylinder r a b
  let D:=radialThinStrip r a b
  let K:=radialThinCylinder r a b
  let g:=V.indicator f
  let gP:=g∘euclideanPlane
  have hV:MeasurableSet V:=measurableSet_Ioo.prod measurableSet_Ioo
  have hZ:MeasurableSet Z:=(radialOpenCylinder_open r a b).measurableSet
  have hVC:V⊆C:=fun _ h=>⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hgm:Measurable g:=by
    have E:g=V.piecewise f (fun _=>0):=by
      funext p
      by_cases hp:p∈V <;> simp [g,hp]
    rw [E]
    exact hf.measurable_piecewise continuousOn_const hV
  have hgi:Integrable g volume:=(integrable_indicator_iff hV).2 (hI.mono_set hVC)
  have hg0(p:OrbitPlane):0≤g p:=by
    by_cases hp:p∈V
    · simpa [g,indicator_of_mem hp] using hf0 p
    · simp [g,indicator_of_notMem hp]
  have hgmP:Measurable gP:=hgm.comp microscopicMeasureEquiv.symm.measurable
  have hgiP:Integrable gP volume:=microscopicMeasureEquiv_preserving.symm.integrable_comp_of_integrable hgi
  have H:=radialThinCylinder_integral_le (ε:=r) (a:=a) (b:=b) (f:=gP)
    hr hgmP (fun z=>hg0 (euclideanPlane z)) hgiP.integrableOn
  have hZK:Z⊆K:=by
    intro z hz
    change ‖radialProj z‖<r∧z 2∈Ioo a b at hz
    change ‖radialProj z‖∈Ico 0 r∧z 2∈Icc a b
    exact ⟨⟨norm_nonneg _,hz.1⟩,Ioo_subset_Icc_self hz.2⟩
  have he:(fun z=>gP (radialFlatPoint3 z))=ᵐ[volume.restrict Z] lift3 f:=by
    filter_upwards [ae_restrict_mem hZ,ae_restrict_of_ae radialProj_ae_ne_zero] with z hz hrad
    have hzV:radialPoint z∈V:=by
      exact ⟨⟨norm_pos_iff.mpr hrad,hz.1⟩,hz.2⟩
    change g (euclideanPlane (microscopicEuclidean (radialPoint z)))=f (radialPoint z)
    rw [microscopicEuclidean_plane,show g (radialPoint z)=f (radialPoint z) from indicator_of_mem hzV f]
  have hD:MeasurableSet D:=radialThinStrip_measurable _ _ _
  let P:=microscopicEuclidean ⁻¹' D
  have hPm:MeasurableSet P:=hD.preimage microscopicEuclidean_smooth.continuous.measurable
  have hPC:P⊆C:=by
    intro p hp
    change p.1∈Ico 0 r∧p.2∈Icc a b at hp
    exact ⟨⟨hp.1.1,hp.1.2.le⟩,hp.2⟩
  have hPi:IntegrableOn g P:=hgi.integrableOn
  have hpack:(∫z in D,gP z)=(∫p in P,g p):=by
    rw [microscopicEuclidean_integral]
    apply setIntegral_congr_fun hPm
    intro p hp
    change g (euclideanPlane (microscopicEuclidean p))=g p
    rw [microscopicEuclidean_plane]
  have hcmp:(∫p in P,g p)≤∫p in C,f p:=by
    have H1:=setIntegral_mono_on hPi (hI.mono_set hPC) hPm (fun p _=>by
      by_cases hp:p∈V
      · rw [show g p=f p from indicator_of_mem hp f]
      · rw [show g p=0 from indicator_of_notMem hp f]
        exact hf0 p)
    exact H1.trans (setIntegral_mono_set hI (Eventually.of_forall hf0) hPC.eventuallySubset)
  refine ⟨(H.1.mono_set hZK).congr he,?_⟩
  calc
    _=∫z in Z,gP (radialFlatPoint3 z):=(integral_congr_ae he).symm
    _≤∫z in K,gP (radialFlatPoint3 z):=
      setIntegral_mono_set H.1 (Eventually.of_forall fun z=>hg0 (euclideanPlane (radialFlatPoint3 z))) hZK.eventuallySubset
    _≤2*Real.pi*r*(∫z in D,gP z):=H.2
    _≤_:=mul_le_mul_of_nonneg_left (hpack.le.trans hcmp) (by positivity)

/-- Genuine value and off-axis gradient squared integrability on the
three-dimensional cylinder, with the actual Haar factor bound. The
formula for the classical derivative is only used away from the null
axis. -/
theorem radialLift3_halfRect_finite_energy {r a b:ℝ}(hr:0<r)
    {u:OrbitPlane→ℝ}
    (hu:ContDiffOn ℝ ∞ u (Ioo 0 r×ˢ Ioo a b))
    (hu0:IntegrableOn (fun p=>(u p)^2) (Icc 0 r×ˢ Icc a b))
    (hu1:IntegrableOn (fun p=>(orbD 0 u p)^2+(orbD 1 u p)^2) (Icc 0 r×ˢ Icc a b)):
    IntegrableOn (fun z=>(lift3 u z)^2) (radialOpenCylinder r a b)∧
      (∫z in radialOpenCylinder r a b,(lift3 u z)^2)≤
        2*Real.pi*r*(∫p in Icc 0 r×ˢ Icc a b,(u p)^2)∧
      IntegrableOn (gradSq (lift3 u)) (radialOpenCylinder r a b)∧
      (∫z in radialOpenCylinder r a b,gradSq (lift3 u) z)≤
        2*Real.pi*r*(∫p in Icc 0 r×ˢ Icc a b,(orbD 0 u p)^2+(orbD 1 u p)^2):=by
  let V:=Ioo (0:ℝ) r×ˢ Ioo a b
  let Z:=radialOpenCylinder r a b
  have hV:IsOpen V:=isOpen_Ioo.prod isOpen_Ioo
  let g:=fun p:OrbitPlane=>(orbD 0 u p)^2+(orbD 1 u p)^2
  have hd(i:OrbitSlot):ContinuousOn (orbD i u) V:=by
    intro p hp
    have hs:=hu.contDiffAt (hV.mem_nhds hp)
    exact (((hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
  have hg:ContinuousOn g V:=((hd 0).pow 2).add ((hd 1).pow 2)
  have A:=radialLift3_halfRect_integrable hr (hu.continuousOn.pow 2) (fun _=>sq_nonneg _) hu0
  have B:=radialLift3_halfRect_integrable hr hg (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) hu1
  have he:lift3 g=ᵐ[volume.restrict Z] gradSq (lift3 u):=by
    filter_upwards [ae_restrict_mem (radialOpenCylinder_open r a b).measurableSet,
      ae_restrict_of_ae radialProj_ae_ne_zero] with z hz hrad
    have hzV:radialPoint z∈V:=⟨⟨norm_pos_iff.mpr hrad,hz.1⟩,hz.2⟩
    exact (radialLift3_gradSq_off_axis hrad
      ((hu.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp))).symm
  exact ⟨A.1,A.2,B.1.congr he,(integral_congr_ae he).symm.le.trans B.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
