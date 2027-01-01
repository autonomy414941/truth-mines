/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitUniformWeakRadius
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLift4SourceIntegrable
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Quantitative ordinary moments on the actual fixed radial cylinders

The true fixed-radius chart sees a subset of one of the existing
unit half windows. Its area-preserving pull and the actual radial
Haar estimates give uniform uncentered regular-energy and forcing
ceilings on the weak cylinders. No improved regularity is asserted.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem staticEdge_half_window_integral {r t0:ℝ}{upper:Bool}{f:E₂→ℝ}
    (hrπ:r≤Real.pi/8)(hf0:∀z,0≤f z)(hi:IntegrableOn f (cornerRegularHalfWindow (t0-r) upper)):
    IntegrableOn (f∘staticEdgeOrbitChart t0 upper) (Icc 0 r×ˢIcc (-r) r)∧
      (∫w in Icc 0 r×ˢIcc (-r) r,(f∘staticEdgeOrbitChart t0 upper) w)≤
        ∫z in cornerRegularHalfWindow (t0-r) upper,f z:=by
  let K:=cornerRegularHalfWindow (t0-r) upper
  let A:=Icc (0:ℝ) r×ˢIcc (-r) r
  let E:=staticEdgeOrbitEquiv t0 upper
  have hsub:A⊆E ⁻¹' K:=by
    intro p hp
    change E p∈cornerPackedRect (t0-r) (t0-r+1) (if upper then Real.pi/4 else 0)
      (if upper then Real.pi/2 else Real.pi/4)
    rw [staticEdgeOrbitEquiv_apply,staticEdgeOrbitChart_coords]
    change t0+p.2∈Icc (t0-r) (t0-r+1)∧
      (if upper then Real.pi/2-p.1 else p.1)∈Icc (if upper then Real.pi/4 else 0)
        (if upper then Real.pi/2 else Real.pi/4)
    refine ⟨⟨by linarith [hp.2.1],by linarith [hp.2.2,Real.pi_lt_four]⟩,?_⟩
    cases upper
    · change 0≤p.1∧p.1≤Real.pi/4
      exact ⟨hp.1.1,hp.1.2.trans (hrπ.trans (by linarith [Real.pi_pos]))⟩
    · change Real.pi/4≤Real.pi/2-p.1∧Real.pi/2-p.1≤Real.pi/2
      constructor <;> linarith [hp.1.1,hp.1.2,Real.pi_pos]
  have hE:=staticEdgeOrbitEquiv_preserving t0 upper
  have hI:IntegrableOn (f∘E) (E⁻¹'K):=(hE.integrableOn_comp_preimage E.measurableEmbedding).2 hi
  have he:f∘E=f∘staticEdgeOrbitChart t0 upper:=funext fun w=>by rw [Function.comp_apply,Function.comp_apply,staticEdgeOrbitEquiv_apply]
  refine ⟨by rw [←he];exact hI.mono_set hsub,?_⟩
  rw [←he]
  calc
    _≤∫w in E⁻¹'K,(f∘E) w:=setIntegral_mono_set hI (Eventually.of_forall fun _=>hf0 _) hsub.eventuallySubset
    _=∫z in K,f z:=hE.setIntegral_preimage_emb E.measurableEmbedding f K

private theorem staticEdge_open_half_maps {r:ℝ}(hrπ:r≤Real.pi/8)(t0:ℝ)(upper:Bool):
    MapsTo (staticEdgeOrbitChart t0 upper) (Ioo 0 r×ˢIoo (-r) r) (nativeCornerStrip 0 (Real.pi/2)):=by
  intro w hw
  rw [staticEdgeOrbitChart_coords]
  change 0<(if upper then Real.pi/2-w.1 else w.1)∧
    (if upper then Real.pi/2-w.1 else w.1)<Real.pi/2
  cases upper
  · change 0<w.1∧w.1<Real.pi/2
    exact ⟨hw.1.1,by linarith [hw.1.2,Real.pi_pos]⟩
  · change 0<Real.pi/2-w.1∧Real.pi/2-w.1<Real.pi/2
    constructor <;> linarith [hw.1.1,hw.1.2,Real.pi_pos]

/-- A uniform true regular half-window H¹ moment gives an explicit
ordinary energy ceiling on the actual three-dimensional cylinders. -/
theorem cornerStatic_radial_regular_uniform_energy
    (v p:E₂→ℝ){r N:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)(_hN:0≤N)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hMom:∀s:ℝ,∀upper:Bool,let K:=cornerRegularHalfWindow s upper
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧(∫z in K,(h z)^2)≤N∧
      IntegrableOn (fun z=>‖fderiv ℝ h z‖^2) K∧(∫z in K,‖fderiv ℝ h z‖^2)≤N):
    ∀t0:ℝ,∀upper:Bool,
      let h:=cornerStaticRegularField v p upper∘staticEdgeOrbitChart t0 upper
      let Z:=radialOpenCylinder r (-r) r
      IntegrableOn (fun z=>(lift3 h z)^2) Z∧(∫z in Z,(lift3 h z)^2)≤2*Real.pi*r*N∧
      IntegrableOn (gradSq (lift3 h)) Z∧(∫z in Z,gradSq (lift3 h) z)≤2*Real.pi*r*N:=by
  intro t0 upper h Z
  let Reg:=cornerStaticRegularField v p upper
  let E:=staticEdgeOrbitChart t0 upper
  let A:=Icc (0:ℝ) r×ˢIcc (-r) r
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=Ioo (0:ℝ) r×ˢIoo (-r) r
  have hmap:MapsTo E V U:=staticEdge_open_half_maps hrπ t0 upper
  have hReg:ContDiffOn ℝ ∞ Reg U:=by
    cases upper
    · exact (hv.log fun z hz=>(hpos z hz).ne').sub hp
    · exact hp
  have hs:ContDiffOn ℝ ∞ h V:=hReg.comp (staticEdgeOrbitChart_smooth _ _).contDiffOn hmap
  have H:=hMom (t0-r) upper
  have hval:=staticEdge_half_window_integral hrπ (fun z=>sq_nonneg (Reg z)) H.1
  have hd:=staticEdge_half_window_integral hrπ (fun z=>sq_nonneg ‖fderiv ℝ Reg z‖) H.2.2.1
  have hEq:(fun w=>‖fderiv ℝ Reg (E w)‖^2)=ᵐ[volume.restrict A]
      fun w=>(orbD 0 h w)^2+(orbD 1 h w)^2:=by
    filter_upwards [staticHalfRect_ae_mem (r:=r)] with w hw
    rw [←planarGradient_norm_fderiv,planarGradient_sq_eq_gradSq]
    exact (staticEdgeOrbit_gradSq t0 upper
      ((hReg.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hmap hw))).differentiableAt (by simp))).symm
  have hI:IntegrableOn (fun w=>(orbD 0 h w)^2+(orbD 1 h w)^2) A:=hd.1.congr hEq
  have hb:(∫w in A,(orbD 0 h w)^2+(orbD 1 h w)^2)≤N:=
    (integral_congr_ae hEq).symm.le.trans (hd.2.trans H.2.2.2)
  have J:=radialLift3_halfRect_finite_energy hr hs hval.1 hI
  exact ⟨J.1,J.2.1.trans (mul_le_mul_of_nonneg_left (hval.2.trans H.2.1) (by positivity)),
    J.2.2.1,J.2.2.2.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

/-- A uniform ordinary moment of the actual unlifted potential,
together with the positive bounded continuous coefficient, gives
explicit force-moment bounds in both genuine radial dimensions. -/
theorem cornerStatic_radial_uniform_force_bounds
    (v σ:E₂→ℝ){Λ Dstar r C:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)(hC:0≤C)
    (hσ:ContinuousOn σ (nativeCornerStrip 0 (Real.pi/2)))
    (hcoeff:∀t0:ℝ,∀upper:Bool,let g:=staticEdgeCoefficient v t0 upper
      let A:=Icc (-r) r×ˢIcc (-r) r
      ContinuousOn g A∧∀w∈A,0≤g w∧g w≤2*C)
    {k N:ℝ}(hk:0<k)(hN:0≤N)
    (hMom:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k) K∧
        (∫z in K,|cornerStaticPotential Λ Dstar σ z|^k)≤N):
    ∀t0:ℝ,∀upper:Bool,
      let g:=staticEdgeCoefficient v t0 upper
      let Qe:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t0 upper
      let Z3:=radialOpenCylinder r (-r) r
      let Z4:=radialOpenCylinder4 r (-r) r
      let F3:=lift3 (fun w=>g w*Qe w/2)
      let F4:=lift4 (fun w=>Qe w*g w)
      IntegrableOn (fun z=>|F3 z|^k) Z3∧
      (∫z in Z3,|F3 z|^k)≤2*Real.pi*r*C^k*N∧
      IntegrableOn (fun z=>|F4 z|^k) Z4∧
      (∫z in Z4,|F4 z|^k)≤(r^2*(surfaceMeasure 3).real univ)*(2*C)^k*N:=by
  intro t0 upper g Qe Z3 Z4 F3 F4
  let A:=Icc (0:ℝ) r×ˢIcc (-r) r
  let V:=Ioo (0:ℝ) r×ˢIoo (-r) r
  let W:=fun z:E₂=>|cornerStaticPotential Λ Dstar σ z|^k
  have hA:MeasurableSet A:=measurableSet_Icc.prod measurableSet_Icc
  have hAB:A⊆Icc (-r) r×ˢIcc (-r) r:=fun _ h=>⟨⟨by linarith [h.1.1],h.1.2⟩,h.2⟩
  have hVA:V⊆A:=fun _ h=>⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hB':cornerRegularHalfWindow (t0-r) upper⊆cornerPackedRect (t0-r) (t0-r+1) 0 (Real.pi/2):=by
    intro z hz
    refine ⟨hz.1,?_⟩
    cases upper
    · have hθ:z 1∈Icc 0 (Real.pi/4):=hz.2
      exact ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
    · have hθ:z 1∈Icc (Real.pi/4) (Real.pi/2):=hz.2
      exact ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have H:=hMom (t0-r)
  have hW0(z:E₂):0≤W z:=Real.rpow_nonneg (abs_nonneg _) _
  have hWI:IntegrableOn W (cornerRegularHalfWindow (t0-r) upper):=H.1.mono_set hB'
  have hWb:(∫z in cornerRegularHalfWindow (t0-r) upper,W z)≤N:=
    (setIntegral_mono_set H.1 (Eventually.of_forall hW0) hB'.eventuallySubset).trans H.2
  have hQI:=staticEdge_half_window_integral hrπ hW0 hWI
  have hQb:(∫w in A,|Qe w|^k)≤N:=hQI.2.trans hWb
  have hgc:ContinuousOn g A:=(hcoeff t0 upper).1.mono hAB
  have hgb(w:OrbitPlane)(hw:w∈A):0≤g w∧g w≤2*C:=(hcoeff t0 upper).2 w (hAB hw)
  have hPot:ContinuousOn (cornerStaticPotential Λ Dstar σ) (nativeCornerStrip 0 (Real.pi/2)):=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hσ))
  have hQV:ContinuousOn Qe V:=hPot.comp
    (staticEdgeOrbitChart_smooth _ _).continuous.continuousOn (staticEdge_open_half_maps hrπ t0 upper)
  -- Work with one scalar multiple of the actual planar product.
  have Hmoment(α:ℝ)(hα:0≤α):
      let F:=fun w:OrbitPlane=>α*(Qe w*g w)
      let f:=fun w=>|F w|^k
      IntegrableOn f A∧(∫w in A,f w)≤(α*(2*C))^k*N∧ContinuousOn f V:=by
    intro F f
    have hEq:f=fun w=>|Qe w|^k*(α*|g w|)^k:=by
      funext w
      change |α*(Qe w*g w)|^k=|Qe w|^k*(α*|g w|)^k
      rw [abs_mul,abs_mul,abs_of_nonneg hα,Real.mul_rpow hα (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _),Real.mul_rpow hα (abs_nonneg _)]
      ring
    have hm:AEStronglyMeasurable f (volume.restrict A):=by
      rw [hEq]
      exact hQI.1.aestronglyMeasurable.mul
        (((continuousOn_const.mul hgc.abs).rpow_const fun _ _=>Or.inr hk.le).aestronglyMeasurable hA)
    have hb(w:OrbitPlane)(hw:w∈A):f w≤(α*(2*C))^k*|Qe w|^k:=by
      rw [hEq]
      change |Qe w|^k*(α*|g w|)^k≤(α*(2*C))^k*|Qe w|^k
      rw [mul_comm ((α*(2*C))^k)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
      rw [abs_of_nonneg (hgb w hw).1]
      exact Real.rpow_le_rpow (mul_nonneg hα (hgb w hw).1)
        (mul_le_mul_of_nonneg_left (hgb w hw).2 hα) hk.le
    have hI:IntegrableOn f A:=by
      apply (hQI.1.const_mul ((α*(2*C))^k)).mono' hm
      filter_upwards [ae_restrict_mem hA] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hb w hw
    have hF:ContinuousOn F V:=continuousOn_const.mul (hQV.mul (hgc.mono hVA))
    refine ⟨hI,?_,hF.abs.rpow_const fun _ _=>Or.inr hk.le⟩
    calc
      _≤∫w in A,(α*(2*C))^k*|Qe w|^k:=setIntegral_mono_on hI (hQI.1.const_mul _) hA hb
      _=(α*(2*C))^k*(∫w in A,|Qe w|^k):=integral_const_mul ..
      _≤_:=mul_le_mul_of_nonneg_left hQb (Real.rpow_nonneg (mul_nonneg hα (by positivity)) _)
  have J:=Hmoment (1/2) (by norm_num)
  have K:=Hmoment 1 zero_le_one
  have E3:=radialLift3_halfRect_integrable hr J.2.2 (fun _=>Real.rpow_nonneg (abs_nonneg _) _) J.1
  have E4:=radialLift4_halfRect_abs_bound hr K.2.2 K.1
  have e3:(fun z=>|F3 z|^k)=lift3 (fun w=>|(1/2:ℝ)*(Qe w*g w)|^k):=by
    funext z
    change |g (radialPoint z)*Qe (radialPoint z)/2|^k=|(1/2:ℝ)*(Qe (radialPoint z)*g (radialPoint z))|^k
    congr 2 <;> ring
  have e4:(fun z=>|F4 z|^k)=lift4 (fun w=>|1*(Qe w*g w)|^k):=by
    funext z
    change |Qe (radialPoint4 z)*g (radialPoint4 z)|^k=|1*(Qe (radialPoint4 z)*g (radialPoint4 z))|^k
    rw [one_mul]
  rw [e3,e4]
  refine ⟨E3.1,?_,E4.1,?_⟩
  · apply E3.2.trans
    have h:=mul_le_mul_of_nonneg_left J.2.1 (by positivity : 0≤2*Real.pi*r)
    rw [show (1/2:ℝ)*(2*C)=C by ring] at h
    change 2*Real.pi*r*(∫w in A,|(1/2:ℝ)*(Qe w*g w)|^k)≤2*Real.pi*r*C^k*N
    simpa only [mul_assoc] using h
  · have E4' : (∫z in Z4,lift4 (fun w=>|1*(Qe w*g w)|^k) z)≤
        (r^2*(surfaceMeasure 3).real univ)*(∫w in A,|1*(Qe w*g w)|^k):=by
      have h : (fun z:E₄=>|lift4 (fun w=>|1*(Qe w*g w)|^k) z|)=lift4 (fun w=>|1*(Qe w*g w)|^k):=by
        funext z
        change abs (|1*(Qe (radialPoint4 z)*g (radialPoint4 z))|^k)=|1*(Qe (radialPoint4 z)*g (radialPoint4 z))|^k
        exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      rw [←h]
      simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using E4.2
    exact E4'.trans (by
      have h:=mul_le_mul_of_nonneg_left K.2.1 (by positivity : 0≤r^2*(surfaceMeasure 3).real univ)
      rw [one_mul] at h
      simpa only [mul_assoc] using h)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
