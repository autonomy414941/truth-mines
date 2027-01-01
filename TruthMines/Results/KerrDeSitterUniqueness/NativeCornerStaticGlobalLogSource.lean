/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalLogDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticLogDensityL4
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStaticOffAxisDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticLogDensityL4
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitMoments
import Mathlib.Tactic

/-! # Actual global logarithmic density trace and source

The local positive-normal equation of the true logarithmic quotient
commutes with its signed time translation. The genuine uniform
first derivative modulus absorbs the singular normal drift, so its
fourth power has a uniform unit-window ordinary integral. The
original inward trace is the actual integral quotient at normal zero.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian Interval BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- At normal zero the true integral quotient is the actual inward
derivative: the normal contraction is constant, and the signed
original chart supplies the literal inward sign. -/
theorem staticEdgeCoefficient_axis_eq (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (t s:ℝ)(upper:Bool):
    staticEdgeCoefficient v t upper (0,s)=cornerInwardDerivative v upper (t+s):=by
  unfold staticEdgeCoefficient edgeDensityQuotient
  have he(θ:ℝ):edgeNormalScale θ (microscopicEuclidean (s,0))=microscopicEuclidean (s,0):=by
    unfold edgeNormalScale
    change microscopicEuclidean (s,θ*0)=_
    rw [mul_zero]
  simp_rw [he]
  rw [intervalIntegral.integral_const,sub_zero,one_smul,edgeDensityLast_affine]
  let x:=microscopicEuclidean (s,0)
  let b:=cornerNormalOffset upper
  have E:polarAffine t b upper x=microscopicEuclidean (t+s,b):=by
    ext i
    fin_cases i
    · exact (polarAffine_coords t b upper x).1
    · change (polarAffine t b upper x) 1=b
      rw [(polarAffine_coords t b upper x).2]
      change b+(if upper then -(0:ℝ) else 0)=b
      cases upper <;> simp
  have hV:polarAffine t b upper x∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    rw [E]
    change -(Real.pi/2)<b∧b<Real.pi
    cases upper <;> simp [b,cornerNormalOffset] <;> linarith [Real.pi_pos]
  have hd: DifferentiableAt ℝ v (polarAffine t b upper x):=
    (hv.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hV)).differentiableAt one_ne_zero
  rw [polarAffine_partial t b upper hd 1,E]
  cases upper <;> simp [polarSign,cornerInwardDerivative,cornerNormalSign,b]

/-- The actual inward copy of the principal potential on a
time-normal strip; the upper edge uses the true angular reflection. -/
def staticEdgeGlobalPotential (Λ Dstar:ℝ)(σ:E₂→ℝ)(upper:Bool):E₂→ℝ:=
  cornerStaticPotential Λ Dstar σ∘polarAffine 0 (cornerNormalOffset upper) upper

/-- The true local logarithmic quotient equation becomes the global
equation on the common positive-normal strip. Only exact chart
transport is used. -/
theorem staticEdgeGlobalLog_source_of_local {Λ Dstar a:ℝ}(ha:0<a)(haπ:a≤Real.pi/4)
    (v σ:E₂→ℝ)(hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (upper:Bool)
    (hlocal:∀t0:ℝ,
      let G:=fun p:OrbitPlane=>Real.log (staticEdgeCoefficient v t0 upper p)
      let Qe:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t0 upper
      let W:=Ioo 0 a×ˢIoo (-a) a
      ContDiffOn ℝ ∞ G W∧∀p∈W,conformalLaplacian 1 G p=
        -Qe p-(2/p.1)*orbD 0 G p-conformalDot 1 G G p):
    let G:=staticEdgeGlobalLogDensity v upper
    let Q:=staticEdgeGlobalPotential Λ Dstar σ upper
    let U:=nativeCornerStrip 0 a
    ContDiffOn ℝ ∞ G U∧
    (∀z∈U,Δ G z= -Q z-(2/z 1)*partialDeriv 1 G z-‖fderiv ℝ G z‖^2)∧
    (∀t:ℝ,G (microscopicEuclidean (t,0))=Real.log (cornerInwardDerivative v upper t)):=by
  let G:=staticEdgeGlobalLogDensity v upper
  let Q:=staticEdgeGlobalPotential Λ Dstar σ upper
  let U:=nativeCornerStrip 0 a
  let W:=Ioo 0 a×ˢIoo (-a) a
  let g:=fun t0=>fun p:OrbitPlane=>Real.log (staticEdgeCoefficient v t0 upper p)
  let E:=fun t0=>staticEdgeOrbitChart t0 false
  let inv:=fun t0:ℝ=>fun z:E₂=>(z 1,z 0-t0)
  have hinv(t0:ℝ):ContDiff ℝ ∞ (inv t0):=by
    change ContDiff ℝ ∞ (fun z:E₂=>(z 1,z 0-t0))
    exact (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.prodMk
      ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.sub contDiff_const)
  have hW:IsOpen W:=isOpen_Ioo.prod isOpen_Ioo
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hEq(t0:ℝ)(z:E₂)(hz:inv t0 z∈W):G z=g t0 (inv t0 z):=by
    have hθ:|z 1|≤Real.pi/4:=by
      change z 1∈Ioo 0 a∧z 0-t0∈Ioo (-a) a at hz
      rw [abs_of_pos hz.1.1]
      exact hz.1.2.le.trans haπ
    change Real.log (staticEdgeCoefficient v 0 upper (z 1,z 0))=
      Real.log (staticEdgeCoefficient v t0 upper (z 1,z 0-t0))
    rw [staticEdgeCoefficient_time_shift v hv t0 (z 0-t0) (z 1) upper hθ,show t0+(z 0-t0)=z 0 by ring]
  have hSmooth:ContDiffOn ℝ ∞ G U:=by
    intro z hz
    let t0:=z 0
    have hw:inv t0 z∈W:=by
      change z 1∈Ioo 0 a∧z 0-t0∈Ioo (-a) a
      exact ⟨hz,by dsimp [t0];rw [sub_self];exact ⟨by linarith,ha⟩⟩
    have H:G=ᶠ[𝓝 z]g t0∘inv t0:=by
      filter_upwards [(hW.preimage (hinv t0).continuous).mem_nhds hw] with x hx
      exact hEq t0 x hx
    exact (((hlocal t0).1.contDiffAt (hW.mem_nhds hw)).comp z (hinv t0).contDiffAt).congr_of_eventuallyEq H |>.contDiffWithinAt
  refine ⟨hSmooth,?_,?_⟩
  · intro z hz
    let t0:=z 0
    let p:OrbitPlane:=(z 1,0)
    have hp:p∈W:=⟨hz,⟨by linarith,ha⟩⟩
    have hzE:staticEdgeOrbitChart t0 false p=z:=by
      rw [staticEdgeOrbitChart_coords]
      change microscopicEuclidean (z 0+0,z 1)=z
      rw [add_zero]
      exact microscopicEuclidean_leftInv z
    have H:g t0=ᶠ[𝓝 p]G∘E t0:=by
      filter_upwards [hW.mem_nhds hp] with q hq
      have hw:inv t0 (E t0 q)=q:=by
        change ((staticEdgeOrbitChart t0 false q) 1,(staticEdgeOrbitChart t0 false q) 0-t0)=q
        rw [staticEdgeOrbitChart_coords]
        change (q.1,t0+q.2-t0)=q
        ext <;> simp
      have h:=hEq t0 (E t0 q) (by rwa [hw])
      rw [hw] at h
      exact h.symm
    have hLap:conformalLaplacian 1 (G∘E t0) p=Δ G z:=by
      have hmap:staticEdgeOrbitChart t0 false p∈U:=hzE.symm▸hz
      have Hc:=staticEdgeOrbit_conductivity t0 false hU (q:=fun _=>1) contDiffOn_const hSmooth hmap
      have hs:ContDiffAt ℝ ∞ (G∘E t0) p:=(hSmooth.contDiffAt (hU.mem_nhds hmap)).comp p (staticEdgeOrbitChart_smooth t0 false).contDiffAt
      change conformalDiv 1 (fun _=>1) (G∘E t0) p=conductivityDiv (fun _=>1) G (E t0 p) at Hc
      rw [orbDiv1_eq contDiffAt_const hs] at Hc
      simp only [one_mul] at Hc
      have HL:conformalLaplacian 1 (G∘E t0) p=orbD 0 (orbD 0 (G∘E t0)) p+orbD 1 (orbD 1 (G∘E t0)) p:=by
        change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (G∘E t0)) p+orbD 1 (orbD 1 (G∘E t0)) p=_
        norm_num
      rw [HL,Hc]
      change conductivityDiv (fun _=>1) G (staticEdgeOrbitChart t0 false p)=Δ G z
      rw [hzE]
      unfold conductivityDiv
      simp only [one_mul]
      rw [euclidean_laplacian_eq_partial_sum (hSmooth.contDiffAt (hU.mem_nhds hz))]
    have hPart:orbD 0 (g t0) p=partialDeriv 1 G z:=by
      rw [corner_orbD_germ H 0,staticEdgeOrbit_partial t0 false]
      · rw [hzE];simp [cornerNormalSign]
      · rw [hzE];exact (hSmooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hDot:conformalDot 1 (g t0) (g t0) p=‖fderiv ℝ G z‖^2:=by
      rw [unitConformalDot_sq,corner_orbD_germ H 0,corner_orbD_germ H 1,
        staticEdgeOrbit_gradSq t0 false]
      · rw [hzE,←gradientMagnitude_sq_eq_gradSq]
        rfl
      · rw [hzE];exact (hSmooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have he:staticEdgeOrbitChart t0 upper p=polarAffine 0 (cornerNormalOffset upper) upper z:=by
      rw [staticEdgeOrbitChart_coords]
      have J:=polarAffine_coords 0 (cornerNormalOffset upper) upper z
      ext i
      fin_cases i
      · change z 0+0=(polarAffine 0 (cornerNormalOffset upper) upper z) 0
        rw [J.1,zero_add,add_zero]
      · change (if upper then Real.pi/2-z 1 else z 1)=(polarAffine 0 (cornerNormalOffset upper) upper z) 1
        rw [J.2];cases upper <;> simp [cornerNormalOffset,sub_eq_add_neg]
    have hP:=(hlocal t0).2 p hp
    change conformalLaplacian 1 (g t0) p=
      -(cornerStaticPotential Λ Dstar σ (staticEdgeOrbitChart t0 upper p))-
      (2/p.1)*orbD 0 (g t0) p-conformalDot 1 (g t0) (g t0) p at hP
    rw [radial_local_laplacian_germ H,hLap,hPart,hDot,he] at hP
    exact hP
  · intro t
    change Real.log (staticEdgeCoefficient v 0 upper (0,t))=_
    rw [staticEdgeCoefficient_axis_eq v hv 0 t upper,zero_add]

private theorem global_unit_normal_integral {δ:ℝ}(_hδ:0<δ)(s:ℝ)
    (F:ℝ→ℝ)(hF:IntegrableOn F (Icc 0 δ)):
    IntegrableOn (fun z:E₂=>F (z 1)) (cornerPackedRect s (s+1) 0 δ)∧
      (∫z in cornerPackedRect s (s+1) 0 δ,F (z 1))=∫d in Icc 0 δ,F d:=by
  let A:=Icc s (s+1)
  let B:=Icc (0:ℝ) δ
  let μ:=volume.restrict A
  let ν:=volume.restrict B
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hi:Integrable (fun p:OrbitPlane=>F p.2) (μ.prod ν):=hF.comp_snd μ
  have hI:IntegrableOn (fun p:OrbitPlane=>F p.2) (A×ˢB):=by
    change Integrable (fun p:OrbitPlane=>F p.2) ((volume:Measure OrbitPlane).restrict (A×ˢB))
    rw [Measure.volume_eq_prod,←Measure.prod_restrict]
    exact hi
  have e:(fun z:E₂=>F (z 1))∘cornerProductChart 0=(fun p:OrbitPlane=>F p.2):=by
    funext p
    rw [Function.comp_apply,(cornerProductChart_coords 0 p).2,zero_add]
  have H:IntegrableOn (fun z:E₂=>F (z 1)) (cornerPackedRect s (s+1) 0 (0+δ)):=
    (cornerPackedRect_integrableOn _ s (s+1) 0 δ).2 (by rw [e];exact hI)
  rw [zero_add] at H
  refine ⟨H,?_⟩
  have J:=cornerPackedRect_integral (fun z:E₂=>F (z 1)) s (s+1) 0 δ
  rw [zero_add] at J
  rw [J]
  change (∫p in A×ˢB,((fun z:E₂=>F (z 1))∘cornerProductChart 0) p)=_
  rw [e,Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod _ hi]
  change (∫x in A, ∫d in B,F d)=_
  rw [setIntegral_const,Measure.real_def,Real.volume_Icc,show s+1-s=1 by ring,ENNReal.toReal_ofReal (by norm_num:0≤(1:ℝ)),one_smul]

private theorem global_edgePotential_unit_moment {Λ Dstar δ N:ℝ}(_hδ:0<δ)(hδπ:δ≤Real.pi/2)
    (σ:E₂→ℝ)(upper:Bool)
    (hMom:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^(4:ℕ)) K∧
        (∫z in K,|cornerStaticPotential Λ Dstar σ z|^4)≤N):
    ∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 δ
      IntegrableOn (fun z=>|staticEdgeGlobalPotential Λ Dstar σ upper z|^4) K∧
        (∫z in K,|staticEdgeGlobalPotential Λ Dstar σ upper z|^4)≤N:=by
  intro s K
  let E:=polarAffine 0 (cornerNormalOffset upper) upper
  let P:=fun z=>|cornerStaticPotential Λ Dstar σ z|^4
  let D:=cornerPackedRect s (s+1) 0 (Real.pi/2)
  have hs:K⊆E⁻¹'D:=by
    intro z hz
    change E z 0∈Icc s (s+1)∧E z 1∈Icc 0 (Real.pi/2)
    have H:=polarAffine_coords 0 (cornerNormalOffset upper) upper z
    rw [H.1,H.2,zero_add]
    refine ⟨hz.1,?_⟩
    cases upper <;> simp [cornerNormalOffset] <;> constructor <;> linarith [hz.2.1,hz.2.2,Real.pi_pos]
  have hI:IntegrableOn (P∘E) (E⁻¹'D):=
    ((polarAffine_preserving 0 (cornerNormalOffset upper) upper).integrableOn_comp_preimage
      (polarAffineEquiv 0 (cornerNormalOffset upper) upper).measurableEmbedding).2 (hMom s).1
  refine ⟨hI.mono_set hs,?_⟩
  change (∫z in K,P (E z))≤N
  calc
    _≤∫z in E⁻¹' D,(P∘E) z:=setIntegral_mono_set hI
      (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) hs.eventuallySubset
    _=∫z in D,P z:=polarAffine_preimage_integral 0 (cornerNormalOffset upper) upper P D
    _≤N:=(hMom s).2

/-- The singular normal drift has a uniform fourth moment in every
unit window. All constants are actual positive-source and first
derivative ceilings. -/
theorem global_log_source_uniform_fourth {a δ D N:ℝ}(hδ:0<δ)(hδa:δ<a)(_hD:0≤D)(hN:0≤N)
    (G Q:E₂→ℝ)
    (hGs:ContDiffOn ℝ ∞ G (nativeCornerStrip 0 a))
    (hP:∀z∈nativeCornerStrip 0 a,Δ G z= -Q z-(2/z 1)*partialDeriv 1 G z-‖fderiv ℝ G z‖^2)
    (hB:∀z:E₂,|z 1|≤δ→‖fderiv ℝ G z‖≤D)
    (h0:∀t:ℝ,partialDeriv 1 G (microscopicEuclidean (t,0))=0)
    {H:ℝ≥0}(hH:∀t:ℝ,HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ G)
      (closedBall (microscopicEuclidean (t,0)) δ))
    (hQ:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 δ
      IntegrableOn (fun z=>|Q z|^4) K∧(∫z in K,|Q z|^4)≤N):
    ∃M≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 δ
      IntegrableOn (fun z=>|Δ G z|^4) K∧(∫z in K,|Δ G z|^4)≤M:=by
  let V:=nativeCornerStrip 0 a
  let J:=∫d in Icc (0:ℝ) δ,d^(-(4/5):ℝ)
  have hJ:0≤J:=setIntegral_nonneg measurableSet_Icc (fun d hd=>Real.rpow_nonneg hd.1 _)
  let L:ℝ:=H
  let M:=27*(N+(2*L)^4*J+δ*(D^8))
  have hM:0≤M:=by dsimp [M,L];positivity
  refine ⟨M,hM,?_⟩
  intro s K
  have hKm:MeasurableSet K:=(cornerPackedRect_compact ..).measurableSet
  have hV:IsOpen V:=nativeCornerStrip_open _ _
  have hDim(z:E₂)(hz:z∈K)(h0z:z 1≠0):z∈V:=
    ⟨lt_of_le_of_ne hz.2.1 h0z.symm,hz.2.2.trans_lt hδa⟩
  have hae:∀ᵐ z∂volume.restrict K,z∈K∧z∈V:=by
    filter_upwards [ae_restrict_mem hKm,ae_mono Measure.restrict_le_self (ae_corner_angle_ne 0)] with z hz h₀
    exact ⟨hz,hDim z hz h₀⟩
  have h1:IntegrableOn (fun d:ℝ=>d^(-(4/5):ℝ)) (Icc 0 δ):=by
    rw [IntegrableOn,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr (by norm_num)
  have Hpow:=global_unit_normal_integral hδ s (fun d=>d^(-(4/5):ℝ)) h1
  have Hconst:=global_unit_normal_integral hδ s (fun _=>D^8) (integrableOn_const measure_Icc_lt_top.ne)
  have hConst: (∫z in K,D^8)=δ*D^8:=by
    rw [Hconst.2,setIntegral_const,Measure.real_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hδ.le];rfl
  have hNormal(z:E₂)(hz:z∈K)(hzV:z∈V):|partialDeriv 1 G z|≤L*(z 1)^(4/5:ℝ):=by
    let y:=microscopicEuclidean (z 0,0)
    have he:z-y=microscopicEuclidean (0,z 1):=by
      ext i
      fin_cases i <;> simp [y,microscopicEuclidean]
    have hd:dist z y≤z 1:=by
      rw [dist_eq_norm,he]
      exact (microscopicEuclidean_norm_le (0,z 1)).trans_eq (by simp [abs_of_pos hzV.1])
    have hzB:z∈closedBall y δ:=hd.trans hz.2.2
    have hyB:y∈closedBall y δ:=mem_closedBall_self hδ.le
    have H0:‖fderiv ℝ G z-fderiv ℝ G y‖≤L*(z 1)^(4/5:ℝ):=by
      have H':=(hH (z 0)).dist_le hzB hyB
      rw [dist_eq_norm (fderiv ℝ G z) (fderiv ℝ G y)] at H'
      norm_num at H'
      exact H'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd (by norm_num)) H.coe_nonneg)
    have hY:partialDeriv 1 G y=0:=h0 (z 0)
    have E:|(fderiv ℝ G z-fderiv ℝ G y) (stdBasis 1)|=|partialDeriv 1 G z|:=by
      change |partialDeriv 1 G z-partialDeriv 1 G y|=_
      rw [hY,sub_zero]
    rw [←E]
    exact ((fderiv ℝ G z-fderiv ℝ G y).le_opNorm (stdBasis 1)).trans (by rw [norm_stdBasis,mul_one];exact H0)
  have hDrift(z:E₂)(hz:z∈K)(hzV:z∈V):
      |(2/z 1)*partialDeriv 1 G z|≤(2*L)*(z 1)^(-(1/5):ℝ):=by
    have hN:0≤(2:ℝ)/z 1:=div_nonneg (by norm_num) hzV.1.le
    rw [abs_mul,abs_of_nonneg hN]
    calc
      _≤(2/z 1)*(L*(z 1)^(4/5:ℝ)):=mul_le_mul_of_nonneg_left (hNormal z hz hzV) hN
      _=2*L*((z 1)^(4/5:ℝ)/z 1):=by ring
      _=_:=by rw [←Real.rpow_sub_one hzV.1.ne',show (4/5:ℝ)-1= -(1/5) by norm_num]
  have hMajor(z:E₂)(hz:z∈K)(hzV:z∈V):
      |Δ G z|^4≤27*(|Q z|^4+(2*L)^4*(z 1)^(-(4/5):ℝ)+D^8):=by
    have hG:‖fderiv ℝ G z‖≤D:=hB z (by rw [abs_of_pos hzV.1];exact hz.2.2)
    have hG2:|‖fderiv ℝ G z‖^2|≤D^2:=by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hG 2
    have H:|Δ G z|≤|Q z|+(2*L)*(z 1)^(-(1/5):ℝ)+D^2:=by
      rw [hP z hzV]
      calc
        _≤abs (-Q z-(2/z 1)*partialDeriv 1 G z)+abs (‖fderiv ℝ G z‖^2):=abs_sub _ _
        _≤(abs (-Q z)+abs ((2/z 1)*partialDeriv 1 G z))+abs (‖fderiv ℝ G z‖^2):=by gcongr;exact abs_sub _ _
        _≤_:=by
          rw [abs_neg]
          exact add_le_add (add_le_add le_rfl (hDrift z hz hzV)) hG2
    calc
      _≤(|Q z|+(2*L)*(z 1)^(-(1/5):ℝ)+D^2)^4:=pow_le_pow_left₀ (abs_nonneg _) H 4
      _≤27*(|Q z|^4+((2*L)*(z 1)^(-(1/5):ℝ))^4+(D^2)^4):=fourth_sum_bound _ _ _
      _=_:=by
        have E:((z 1)^(-(1/5):ℝ))^4=(z 1)^(-(4/5):ℝ):=by
          rw [←Real.rpow_natCast,←Real.rpow_mul hzV.1.le]
          norm_num
        rw [mul_pow,E];ring
  have hMajI:IntegrableOn (fun z=>27*(|Q z|^4+(2*L)^4*(z 1)^(-(4/5):ℝ)+D^8)) K:=
    (((hQ s).1.add (Hpow.1.const_mul ((2*L)^4))).add Hconst.1).const_mul 27
  have hLapC:ContinuousOn (Δ G) V:=by
    have H(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i G) V:=
      (hGs.fderiv_of_isOpen hV (m:=∞) (by simp)).clm_apply contDiffOn_const
    have H'(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i (partialDeriv i G)) V:=
      ((H i).fderiv_of_isOpen hV (m:=∞) (by simp)).clm_apply contDiffOn_const
    apply ((H' 0).continuousOn.add (H' 1).continuousOn).congr
    intro z hz
    rw [euclidean_laplacian_eq_partial_sum (hGs.contDiffAt (hV.mem_nhds hz)),Fin.sum_univ_two]
    rfl
  have hmeas:Measurable (V.indicator (fun z=>|Δ G z|^4)):=by
    classical
    rw [show V.indicator (fun z=>|Δ G z|^4)=V.piecewise (fun z=>|Δ G z|^4) (fun _=>0) by
      funext z;by_cases hz:z∈V <;> simp [hz] ]
    exact (hLapC.abs.pow 4).measurable_piecewise continuousOn_const hV.measurableSet
  have hInt:IntegrableOn (fun z=>|Δ G z|^4) K:=by
    apply hMajI.mono'
    · exact hmeas.aestronglyMeasurable.congr (hae.mono fun z hz=>indicator_of_mem hz.2 _)
    · filter_upwards [hae] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hMajor z hz.1 hz.2
  refine ⟨hInt,?_⟩
  calc
    _≤∫z in K,27*(|Q z|^4+(2*L)^4*(z 1)^(-(4/5):ℝ)+D^8):=
      integral_mono_ae hInt hMajI (hae.mono fun z hz=>hMajor z hz.1 hz.2)
    _=27*((∫z in K,|Q z|^4)+(2*L)^4*J+δ*D^8):=by
      have I1:=integral_add ((hQ s).1.add (Hpow.1.const_mul ((2*L)^4))) Hconst.1
      change (∫z in K,|Q z|^4+(2*L)^4*(z 1)^(-(4/5):ℝ)+D^8)=
        (∫z in K,|Q z|^4+(2*L)^4*(z 1)^(-(4/5):ℝ))+(∫z in K,D^8) at I1
      have I2:=integral_add (hQ s).1 (Hpow.1.const_mul ((2*L)^4))
      change (∫z in K,|Q z|^4+(2*L)^4*(z 1)^(-(4/5):ℝ))=
        (∫z in K,|Q z|^4)+(∫z in K,(2*L)^4*(z 1)^(-(4/5):ℝ)) at I2
      rw [integral_const_mul,I1,I2,integral_const_mul,Hpow.2,hConst]
    _≤M:=by dsimp [M];linarith [(hQ s).2]

/-- The actual global logarithmic coefficient has its exact inward
trace, the actual equation on a common positive-normal strip, and
uniform fourth source moments on every unit window of a smaller
strip. No conformal boundary extension is inferred. -/
theorem nativeCornerD0Normalized_positive_limit_global_log_source
    {Λ r0 δ B d Mmax dstar Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hDstar:0<Dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v p σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (hQUniform:∀k:ℝ,0<k→∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k) K∧
      (∫z in K,|cornerStaticPotential Λ Dstar σ z|^k)≤N):
    ∃δ0>0,δ0≤Real.pi/8∧∀upper:Bool,
      let G:=staticEdgeGlobalLogDensity v upper
      let Qe:=staticEdgeGlobalPotential Λ Dstar σ upper
      ContDiffOn ℝ ∞ G (nativeCornerStrip 0 (2*δ0))∧
      (∀z∈nativeCornerStrip 0 (2*δ0),Δ G z= -Qe z-(2/z 1)*partialDeriv 1 G z-‖fderiv ℝ G z‖^2)∧
      (∀t:ℝ,G (microscopicEuclidean (t,0))=Real.log (cornerInwardDerivative v upper t))∧
      ∃M≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 δ0
        IntegrableOn (fun z=>|Δ G z|^4) K∧(∫z in K,|Δ G z|^4)≤M:=by
  obtain ⟨rA,hrA,hA,K,HA⟩:=nativeCornerD0Normalized_positive_limit_uniform_density_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom hQUniform
  have H0:=nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin v hlim
  obtain ⟨rB,hrB,hB',H,HB⟩:=cornerStatic_edge_density_quotient_uniform v hv1 H0 hzero hodd₀ hodd₁ hc hC hsine
  let r:=min rA rB
  have hr':0<r:=lt_min hrA hrB
  have hAr:r≤rA:=min_le_left _ _
  have hBr:r≤rB:=min_le_right _ _
  let a:=r/64
  have ha:0<a:=by dsimp [a];positivity
  have haπ:a≤Real.pi/4:=by dsimp [a];linarith [hA,Real.pi_pos]
  obtain ⟨ρ,hρ,hρπ,L,hL,D,hD,HL⟩:=nativeCornerD0Normalized_positive_limit_global_log_density_C1
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom hQUniform
  let δ0:=min (a/2) (ρ/2)
  have hδ0:0<δ0:=lt_min (by positivity) (by positivity)
  have hδa:δ0≤a/2:=min_le_left _ _
  have hδρ:δ0≤ρ/2:=min_le_right _ _
  have hδπ:δ0≤Real.pi/8:=by linarith
  obtain ⟨N,hN,HN⟩:=hQUniform 4 (by norm_num)
  have HN':∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^(4:ℕ)) K∧
        (∫z in K,|cornerStaticPotential Λ Dstar σ z|^4)≤N:=by
    intro s K
    simpa only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using HN s
  refine ⟨δ0,hδ0,hδπ,?_⟩
  intro upper G Qe
  have hlocal:∀t0:ℝ,
      let Gt:=fun p:OrbitPlane=>Real.log (staticEdgeCoefficient v t0 upper p)
      let Qt:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t0 upper
      let W:=Ioo 0 a×ˢIoo (-a) a
      ContDiffOn ℝ ∞ Gt W∧∀p∈W,conformalLaplacian 1 Gt p=
        -Qt p-(2/p.1)*orbD 0 Gt p-conformalDot 1 Gt Gt p:=by
    intro t0 Gt Qt W
    obtain ⟨_,hfac,_,_,_,_,_⟩:=HB t0 upper
    obtain ⟨_,_,_,hf,hposf,hhf,hzero'⟩:=HA t0 upper
    have hsub:Icc (-r) r⊆Icc (-rB) rB:=fun x hx=>⟨by linarith [hx.1],hx.2.trans hBr⟩
    have hfac':∀w∈Icc (-r) r×ˢIcc (-r) r,
        v (staticEdgeOrbitChart t0 upper w)=w.1*staticEdgeCoefficient v t0 upper w:=by
      intro w hw
      have J:=hfac (microscopicEuclidean (w.2,w.1)) ⟨hsub hw.2,hsub hw.1⟩
      rw [staticEdgeOrbitChart_coords]
      exact J
    have haxis:∀s∈Icc (-r) r,staticEdgeCoefficient v t0 upper (0,s)=cornerInwardDerivative v upper (t0+s):=
      fun s _=>staticEdgeCoefficient_axis_eq v hv1 t0 s upper
    have hW:=cornerStatic_log_density_extension hr' (hAr.trans hA) hc hC v σ t0 upper hv hσ hQ (hQmom 4 (by norm_num))
      hfac' haxis (hf.mono (ball_subset_ball (by linarith)))
      (fun z hz=>⟨(hposf z (closedBall_subset_closedBall (by linarith) hz)).1,(hposf z (closedBall_subset_closedBall (by linarith) hz)).2.1⟩)
      (fun s hs=>hzero' s (hs.trans (by linarith)))
      (hhf.mono (closedBall_subset_closedBall (by linarith)))
    exact ⟨hW.2.2.2.1,hW.2.2.2.2.1⟩
  obtain ⟨hGs,hPde,htrace⟩:=staticEdgeGlobalLog_source_of_local ha haπ v σ hv1 upper hlocal
  have hsub:nativeCornerStrip 0 (2*δ0)⊆nativeCornerStrip 0 a:=
    fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  obtain ⟨_,hG,hNormal,Hlog,hHold⟩:=HL upper
  have hQe:=global_edgePotential_unit_moment (Λ:=Λ) (Dstar:=Dstar) hδ0
    (hδπ.trans (by linarith [Real.pi_pos])) σ upper HN'
  obtain ⟨M,hM,HM⟩:=global_log_source_uniform_fourth hδ0 (by linarith : δ0<a) hD hN G Qe hGs hPde
    (fun z hz=>(hG z (hz.trans (by linarith))).2) hNormal
    (fun t=>(hHold t).mono (closedBall_subset_closedBall (by linarith)))
    hQe
  exact ⟨hGs.mono hsub,fun z hz=>hPde z (hsub hz),htrace,M,hM,HM⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
