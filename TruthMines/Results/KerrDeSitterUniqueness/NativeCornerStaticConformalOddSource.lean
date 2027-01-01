/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitUniformSignedRegular
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticZeroLineTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddReflectionMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticConditionalNeumann
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalLogSource
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticLogDensityL4
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitFiniteEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # Actual scalar conformal difference

On the positive inward strip the extended regular field is the original
regular field, hence all its interior derivatives are the genuine
ones. The logarithmic density has an actual fourth source moment;
the scalar equation gives the fourth source moment of the difference.
The zero L¹ trace then permits odd distributional reflection.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true scalar difference in inward coordinates. -/
def staticCornerConformalDifference (v σ h:E₂→ℝ)(upper:Bool)(z:E₂):ℝ:=
  σ (polarAffine 0 (cornerNormalOffset upper) upper z)+h z-staticEdgeGlobalLogDensity v upper z

/-- The exact interior derivative transfer, using equality on an open
strip rather than an assumed derivative of an extended field. -/
theorem staticCornerConformalDifference_equation {a Λ Dstar:ℝ}(_ha:0<a)(haπ:a≤Real.pi/2)
    (v p σ h:E₂→ℝ)(upper:Bool)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hS:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)
    (he:∀z∈nativeCornerStrip 0 a,h z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hG:ContDiffOn ℝ ∞ (staticEdgeGlobalLogDensity v upper) (nativeCornerStrip 0 a)):
    let u:=staticCornerConformalDifference v σ h upper
    ContDiffOn ℝ ∞ u (nativeCornerStrip 0 a)∧
    ∀z∈nativeCornerStrip 0 a,Δ u z= -‖fderiv ℝ h z‖^2-staticEdgeGlobalPotential Λ Dstar σ upper z/2-
      Δ (staticEdgeGlobalLogDensity v upper) z:=by
  intro u
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip 0 a
  let E:=polarAffine 0 (cornerNormalOffset upper) upper
  let f:=cornerStaticRegularField v p upper
  let G:=staticEdgeGlobalLogDensity v upper
  let w:=fun z=>σ z+f z
  let Q:=cornerStaticPotential Λ Dstar σ
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hV:IsOpen V:=nativeCornerStrip_open _ _
  have hmap:MapsTo E V U:=by
    intro z hz
    change 0<E z 1∧E z 1<Real.pi/2
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper z).2]
    cases upper <;> simp [cornerNormalOffset] <;> constructor <;> linarith [hz.1,hz.2,Real.pi_pos]
  have hf:ContDiffOn ℝ ∞ f U:=by
    cases upper
    · exact (hv.log fun z hz=>(hpos z hz).ne').sub hp
    · exact hp
  have hw:ContDiffOn ℝ ∞ w U:=hσ.add hf
  have hE:ContDiff ℝ ∞ E:=polarAffine_smooth _ _ _
  have hh:ContDiffOn ℝ ∞ h V:=(hf.comp hE.contDiffOn hmap).congr he
  have hσe:ContDiffOn ℝ ∞ (σ∘E) V:=hσ.comp hE.contDiffOn hmap
  have hu:ContDiffOn ℝ ∞ u V:=(hσe.add hh).sub hG
  refine ⟨hu,?_⟩
  intro z hz
  have hx:=hmap hz
  have hwAt:=hw.contDiffAt (hU.mem_nhds hx)
  have hfAt:=hf.contDiffAt (hU.mem_nhds hx)
  have hW:ContDiffAt ℝ ∞ (w∘E) z:=hwAt.comp z hE.contDiffAt
  have hGA:=hG.contDiffAt (hV.mem_nhds hz)
  have hnh:h=ᶠ[𝓝 z] (f∘E):=by
    filter_upwards [hV.mem_nhds hz] with y hy
    exact he y hy
  have hnu:u=ᶠ[𝓝 z] (fun y=>(w∘E) y-G y):=by
    filter_upwards [hV.mem_nhds hz] with y hy
    change σ (E y)+h y-G y=σ (E y)+f (E y)-G y
    rw [he y hy]
  have hL:Δ u z=Δ w (E z)-Δ G z:=by
    rw [(InnerProductSpace.laplacian_congr_nhds hnu).eq_of_nhds]
    change Δ ((w∘E)-G) z=Δ w (E z)-Δ G z
    rw [(hW.of_le (by simp)).laplacian_sub (hGA.of_le (by simp)),
      polarAffine_laplacian _ _ _ hwAt]
  have hD:‖fderiv ℝ h z‖=‖planarGradient f (E z)‖:=by
    rw [hnh.fderiv_eq,polarAffine_fderiv_norm _ _ _ (hfAt.differentiableAt (by simp)),
      planarGradient_norm_fderiv]
  have H:=cornerStatic_regularFields_energy_traceless hU hv hp hσ hpos hQ hP hS (E z) hx
  have heq:-(Δ w (E z))=‖planarGradient f (E z)‖^2+Q (E z)/2:=by
    cases upper
    · exact H.1
    · exact H.2.1
  change Δ u z= -‖fderiv ℝ h z‖^2-Q (E z)/2-Δ G z
  rw [hL,hD]
  linarith

private theorem inward_nonneg_unit_moment {r N:ℝ}(hrπ:r≤Real.pi/2)
    (f:E₂→ℝ)(hf:∀z,0≤f z)(upper:Bool)
    (hMom:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn f K∧(∫z in K,f z)≤N):
    ∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 r
      let E:=polarAffine 0 (cornerNormalOffset upper) upper
      IntegrableOn (f∘E) K∧(∫z in K,f (E z))≤N:=by
  intro s K E
  let D:=cornerPackedRect s (s+1) 0 (Real.pi/2)
  have hs:K⊆E⁻¹'D:=by
    intro z hz
    change E z 0∈Icc s (s+1)∧E z 1∈Icc 0 (Real.pi/2)
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper z).1,
      (polarAffine_coords 0 (cornerNormalOffset upper) upper z).2,zero_add]
    refine ⟨hz.1,?_⟩
    cases upper <;> simp [cornerNormalOffset] <;> constructor <;> linarith [hz.2.1,hz.2.2,Real.pi_pos]
  have hI:IntegrableOn (f∘E) (E⁻¹'D):=
    ((polarAffine_preserving 0 (cornerNormalOffset upper) upper).integrableOn_comp_preimage
      (polarAffineEquiv 0 (cornerNormalOffset upper) upper).measurableEmbedding).2 (hMom s).1
  exact ⟨hI.mono_set hs,(setIntegral_mono_set hI
    (Eventually.of_forall fun z=>hf (E z)) hs.eventuallySubset).trans
      ((polarAffine_preimage_integral 0 (cornerNormalOffset upper) upper f D).le.trans (hMom s).2)⟩

private theorem abs_le_one_add_threeHalves (x:ℝ):|x|≤1+|x|^(3/2:ℝ):=by
  by_cases h:|x|≤1
  · linarith [Real.rpow_nonneg (abs_nonneg x) (3/2:ℝ)]
  · have H:|x|^((1:ℝ))≤|x|^(3/2:ℝ):=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)
    rw [Real.rpow_one] at H
    linarith

private theorem abs_le_one_add_fourth (x:ℝ):|x|≤1+|x|^4:=by
  by_cases h:|x|≤1
  · linarith [pow_nonneg (abs_nonneg x) 4]
  · have H:|x|^((1:ℝ))≤|x|^(4:ℝ):=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)
    rw [Real.rpow_one,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at H
    linarith

private theorem local_scalar_measurable_on_rect {r a s:ℝ}(_hr:0<r)(hra:r<a)
    {f:E₂→ℝ}(hf:ContinuousOn f (nativeCornerStrip 0 a)):
    AEStronglyMeasurable f (volume.restrict (cornerPackedRect s (s+1) 0 r)):=by
  let V:=nativeCornerStrip 0 a
  let K:=cornerPackedRect s (s+1) 0 r
  have hVm:MeasurableSet V:=(nativeCornerStrip_open _ _).measurableSet
  have hKm:MeasurableSet K:=(cornerPackedRect_compact ..).measurableSet
  have he:∀ᵐ z∂volume.restrict K,z∈V:=by
    filter_upwards [ae_restrict_mem hKm,ae_mono Measure.restrict_le_self (ae_corner_angle_ne 0)] with z hz h0
    exact ⟨lt_of_le_of_ne hz.2.1 h0.symm,hz.2.2.trans_lt hra⟩
  have hM:Measurable (V.indicator f):=by
    classical
    rw [show V.indicator f=V.piecewise f (fun _=>0) by funext z;by_cases hz:z∈V <;> simp [hz]]
    exact hf.measurable_piecewise continuousOn_const hVm
  exact hM.aestronglyMeasurable.congr (he.mono fun z hz=>indicator_of_mem hz _)

/-- True unit moments of the interior scalar difference and its
Laplacian. The quantities on the boundary itself are harmless by
the actual null-edge statement, not by assigning them smooth values. -/
theorem staticCornerConformalDifference_unit_moments
    {r a Λ Dstar M L W NS NQ NG:ℝ}(hr:0<r)(hra:r<a)(hrπ:r≤Real.pi/2)
    (hM:0≤M)(hL:0≤L)(_hW:0≤W)(hNS:0≤NS)(hNQ:0≤NQ)(hNG:0≤NG)
    (v σ h:E₂→ℝ)(upper:Bool)
    (hBs:∀z:E₂,|z 1|≤r→|h z|≤M∧‖fderiv ℝ h z‖≤W)
    (hBG:∀z:E₂,|z 1|≤r→|staticEdgeGlobalLogDensity v upper z|≤L)
    (hσ:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|σ z|^(3/2:ℝ)) K∧(∫z in K,|σ z|^(3/2:ℝ))≤NS)
    (hQ:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^(4:ℕ)) K∧
      (∫z in K,|cornerStaticPotential Λ Dstar σ z|^4)≤NQ)
    (hG:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 r
      IntegrableOn (fun z=>|Δ (staticEdgeGlobalLogDensity v upper) z|^4) K∧
      (∫z in K,|Δ (staticEdgeGlobalLogDensity v upper) z|^4)≤NG)
    (hu:ContDiffOn ℝ ∞ (staticCornerConformalDifference v σ h upper) (nativeCornerStrip 0 a))
    (hP:∀z∈nativeCornerStrip 0 a,Δ (staticCornerConformalDifference v σ h upper) z=
      -‖fderiv ℝ h z‖^2-staticEdgeGlobalPotential Λ Dstar σ upper z/2-
      Δ (staticEdgeGlobalLogDensity v upper) z):
    ∃N₁≥0,∃N₄≥0,∀s:ℝ,
      let K:=cornerPackedRect s (s+1) 0 r
      let u:=staticCornerConformalDifference v σ h upper
      IntegrableOn u K∧(∫z in K,|u z|)≤N₁∧
      IntegrableOn (Δ u) K∧(∫z in K,|Δ u z|)≤r+N₄∧
      IntegrableOn (fun z=>|Δ u z|^4) K∧(∫z in K,|Δ u z|^4)≤N₄:=by
  let u:=staticCornerConformalDifference v σ h upper
  let V:=nativeCornerStrip 0 a
  let E:=polarAffine 0 (cornerNormalOffset upper) upper
  let G:=staticEdgeGlobalLogDensity v upper
  let Q:=staticEdgeGlobalPotential Λ Dstar σ upper
  let N₁:=NS+r*(1+M+L)
  let N₄:=27*(r*W^8+NQ+NG)
  refine ⟨N₁,by dsimp [N₁];positivity,N₄,by dsimp [N₄];positivity,?_⟩
  intro s K u'
  have hV:IsOpen V:=nativeCornerStrip_open _ _
  have hKm:MeasurableSet K:=(cornerPackedRect_compact ..).measurableSet
  have hae:∀ᵐ z∂volume.restrict K,z∈K∧z∈V:=by
    filter_upwards [ae_restrict_mem hKm,ae_mono Measure.restrict_le_self (ae_corner_angle_ne 0)] with z hz h0
    exact ⟨hz,lt_of_le_of_ne hz.2.1 h0.symm,hz.2.2.trans_lt hra⟩
  have hwσ:=inward_nonneg_unit_moment hrπ (fun z=>|σ z|^(3/2:ℝ))
    (fun z=>Real.rpow_nonneg (abs_nonneg _) _) upper hσ s
  have hq:=global_edgePotential_unit_moment hr hrπ σ upper hQ s
  have Hconst (k:ℝ):IntegrableOn (fun _:E₂=>k) K∧(∫z in K,k)=r*k:=by
    have H:=global_unit_normal_integral hr s (fun _:ℝ=>k) (integrableOn_const measure_Icc_lt_top.ne)
    refine ⟨H.1,?_⟩
    rw [H.2,setIntegral_const,Measure.real_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hr.le]
    rfl
  let A:=fun z=>|σ (E z)|^(3/2:ℝ)+(1+M+L)
  have hAI:IntegrableOn A K:=hwσ.1.add (Hconst _).1
  have hA(z:E₂)(hz:z∈K):|u z|≤A z:=by
    have hd:|z 1|≤r:=by rw [abs_of_nonneg hz.2.1];exact hz.2.2
    calc
      _≤|σ (E z)+h z|+|G z|:=abs_sub _ _
      _≤|σ (E z)|+|h z|+|G z|:=by linarith [abs_add_le (σ (E z)) (h z)]
      _≤A z:=by dsimp [A];linarith [abs_le_one_add_threeHalves (σ (E z)),(hBs z hd).1,hBG z hd]
  have hIa:IntegrableOn u K:=hAI.mono'
    (local_scalar_measurable_on_rect hr hra hu.continuousOn)
    (hae.mono fun z hz=>by rw [Real.norm_eq_abs];exact hA z hz.1)
  have hAB:(∫z in K,A z)≤N₁:=by
    have H:=integral_add hwσ.1 (Hconst (1+M+L)).1
    change (∫z in K,A z)=(∫z in K,|σ (E z)|^(3/2:ℝ))+(∫z in K,1+M+L) at H
    rw [H,(Hconst _).2]
    dsimp [N₁]
    linarith [hwσ.2]
  have hLapC:ContinuousOn (Δ u) V:=by
    have H(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i u) V:=
      (hu.fderiv_of_isOpen hV (m:=∞) (by simp)).clm_apply contDiffOn_const
    have H'(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i (partialDeriv i u)) V:=
      ((H i).fderiv_of_isOpen hV (m:=∞) (by simp)).clm_apply contDiffOn_const
    apply ((H' 0).continuousOn.add (H' 1).continuousOn).congr
    intro z hz
    rw [euclidean_laplacian_eq_partial_sum (hu.contDiffAt (hV.mem_nhds hz)),Fin.sum_univ_two]
    rfl
  let J:=fun z=>27*(W^8+|Q z|^4+|Δ G z|^4)
  have hJI:IntegrableOn J K:=(((Hconst (W^8)).1.add hq.1).add (hG s).1).const_mul 27
  have hJ(z:E₂)(hz:z∈K)(hzV:z∈V):|Δ u z|^4≤J z:=by
    have hd:|z 1|≤r:=by rw [abs_of_nonneg hz.2.1];exact hz.2.2
    have hnorm:‖fderiv ℝ h z‖^2≤W^2:=pow_le_pow_left₀ (norm_nonneg _) (hBs z hd).2 2
    have hhalf:|Q z/2|≤|Q z|:=by rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith [abs_nonneg (Q z)]
    have H:|Δ u z|≤W^2+|Q z|+|Δ G z|:=by
      rw [hP z hzV]
      calc
        _≤|-‖fderiv ℝ h z‖^2-Q z/2|+|Δ G z|:=abs_sub _ _
        _≤|-‖fderiv ℝ h z‖^2|+|Q z/2|+|Δ G z|:=by gcongr;exact abs_sub _ _
        _≤_:=by rw [abs_neg,abs_of_nonneg (sq_nonneg _)];linarith
    calc
      _≤(W^2+|Q z|+|Δ G z|)^4:=pow_le_pow_left₀ (abs_nonneg _) H 4
      _≤27*((W^2)^4+|Q z|^4+|Δ G z|^4):=fourth_sum_bound _ _ _
      _=J z:=by dsimp [J];ring
  have hI4:IntegrableOn (fun z=>|Δ u z|^4) K:=hJI.mono'
    (local_scalar_measurable_on_rect hr hra (hLapC.abs.pow 4))
    (hae.mono fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact hJ z hz.1 hz.2)
  have hJB:(∫z in K,J z)≤N₄:=by
    have I1:=integral_add ((Hconst (W^8)).1.add hq.1) (hG s).1
    change (∫z in K,W^8+|Q z|^4+|Δ G z|^4)=
      (∫z in K,W^8+|Q z|^4)+(∫z in K,|Δ G z|^4) at I1
    have I2:=integral_add (Hconst (W^8)).1 hq.1
    change (∫z in K,W^8+|Q z|^4)=(∫z in K,W^8)+(∫z in K,|Q z|^4) at I2
    dsimp [J]
    rw [integral_const_mul,I1,I2,(Hconst _).2]
    dsimp [N₄]
    linarith [hq.2,(hG s).2]
  have h4:(∫z in K,|Δ u z|^4)≤N₄:=(integral_mono_ae hI4 hJI (hae.mono fun z hz=>hJ z hz.1 hz.2)).trans hJB
  have hFI:IntegrableOn (Δ u) K:=((Hconst (1:ℝ)).1.add hI4).mono'
    (local_scalar_measurable_on_rect hr hra hLapC)
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact abs_le_one_add_fourth _)
  refine ⟨hIa,(integral_mono_ae hIa.abs hAI (hae.mono fun z hz=>hA z hz.1)).trans hAB,
    hFI,?_,hI4,h4⟩
  have hIplus:IntegrableOn (fun z=>1+|Δ u z|^4) K:=(Hconst (1:ℝ)).1.add hI4
  calc
    _≤∫z in K,1+|Δ u z|^4:=integral_mono_ae hFI.abs hIplus
      (Eventually.of_forall fun z=>abs_le_one_add_fourth _)
    _=(∫z in K,(1:ℝ))+(∫z in K,|Δ u z|^4):=integral_add (Hconst (1:ℝ)).1 hI4
    _≤r+N₄:=by rw [(Hconst _).2,mul_one];linarith

/-- Reflection and quantitative ball moments of the genuine scalar
difference once its actual ordinary trace and moments have been proved. -/
theorem staticCornerConformalDifference_odd_weak {r N₁ N₄:ℝ}(hr:0<r)
    (u:E₂→ℝ)(hu:ContDiffOn ℝ ∞ u (nativeCornerStrip 0 r))
    (htrace:ZeroLineL1Trace r u)
    (hMom:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 r
      IntegrableOn u K∧(∫z in K,|u z|)≤N₁∧
      IntegrableOn (Δ u) K∧(∫z in K,|Δ u z|)≤r+N₄∧
      IntegrableOn (fun z=>|Δ u z|^4) K∧(∫z in K,|Δ u z|^4)≤N₄):
    let w:=zeroTraceOddExtension r u
    let f:=zeroTraceOddExtension r (Δ u)
    (∀φ:E₂→ℝ,IsSmoothTestOn (nativeCornerStrip (-r) r) φ→
      Integrable (fun z=>w z*Δ φ z)∧Integrable (fun z=>f z*φ z)∧
      (∫z,w z*Δ φ z)=∫z,f z*φ z)∧
    ∀R:ℝ,0<R→8*R≤r→16*R≤1→∀t:ℝ,
      let A:=ball (microscopicEuclidean (t,0)) (8*R)
      IntegrableOn w A∧(∫z in A,|w z|)≤2*N₁∧
      IntegrableOn f A∧(∫z in A,|f z|)≤2*(r+N₄)∧
      MemLp f (ENNReal.ofReal 4) (volume.restrict A)∧
      (∫z in A,|f z|^(4:ℝ))≤2*N₄:=by
  intro w f
  refine ⟨zeroLineL1Trace_odd_poisson hr hu (fun _ _=>rfl)
    (fun a b _=>rectangle_integrable_of_unit (fun s=>(hMom s).1) a b)
    (fun a b _=>rectangle_integrable_of_unit (fun s=>(hMom s).2.2.1) a b) htrace,?_⟩
  intro R hR hRr hR1 t A
  let s:=t-8*R
  have H:=hMom s
  obtain ⟨hw,_,hwB,_⟩:=zeroTraceOddExtension_ball_moment hR hRr hR1 (by norm_num:0<(1:ℝ)) u t
    H.1 (by simpa only [IntegrableOn,Real.rpow_one,s] using H.1.abs) (by simpa only [Real.rpow_one] using H.2.1)
  obtain ⟨hf,_,hfB,_⟩:=zeroTraceOddExtension_ball_moment hR hRr hR1 (by norm_num:0<(1:ℝ)) (Δ u) t
    H.2.2.1 (by simpa only [IntegrableOn,Real.rpow_one,s] using H.2.2.1.abs) (by simpa only [Real.rpow_one] using H.2.2.2.1)
  obtain ⟨_,_,hF4,hFmem⟩:=zeroTraceOddExtension_ball_moment hR hRr hR1 (by norm_num:0<(4:ℝ)) (Δ u) t H.2.2.1
    (by simpa only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using H.2.2.2.2.1)
    (by simpa only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using H.2.2.2.2.2)
  exact ⟨hw,by simpa only [Real.rpow_one] using hwB,hf,by simpa only [Real.rpow_one] using hfB,hFmem,hF4⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
