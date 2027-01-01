/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeDensityQuotient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeNormalChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxisWeakSolution4
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLift4SourceIntegrable
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Actual local static density equation at either collapsed edge

The signed positive-window density yields the continuous even
normal coefficient already constructed by the integral quotient.
The actual normal-first chart transfers its classical equation,
value and gradient energy, and integrable cosmological source to
four dimensions. The real weak axis-removal theorem then gives
the native weak equation for this continuous coefficient.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine four-dimensional weak density equation at the same
prescribed radius as the original signed edge quotient. -/
theorem cornerStatic_edge_density_radial_weak_at_radius
    {Λ Dstar:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(v σ:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hvSmooth:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hEq:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -(2*Λ*Dstar*Real.exp (2*σ z))*v z)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,
      IntegrableOn (fun z=>|2*Λ*Dstar*Real.exp (2*σ z)|^k) (cornerPackedRect a b 0 (Real.pi/2)))
    (t0:ℝ)(upper:Bool){ρ:ℝ}(hρ:0<ρ)
    (hρV:closedBall (microscopicEuclidean (t0,cornerNormalOffset upper)) ρ⊆
      nativeCornerStrip (-(Real.pi/2)) Real.pi)
    {H:ℝ≥0}(hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v)
      (closedBall (microscopicEuclidean (t0,cornerNormalOffset upper)) ρ)):
      let r:=min (ρ/4) (Real.pi/8)
      let fTan:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
      let g:=fun p:OrbitPlane=>edgeDensityQuotient fTan (microscopicEuclidean (p.2,p.1))
      let Qe:=fun p:OrbitPlane=>2*Λ*Dstar*Real.exp (2*σ (staticEdgeOrbitChart t0 upper p))
      let Z:=radialOpenCylinder4 r (-r) r
      ContinuousOn g (Icc (-r) r×ˢIcc (-r) r)∧
      (∀p∈Icc (-r) r×ˢIcc (-r) r,4*c/Real.pi≤g p∧g p≤2*C)∧
      (∀p∈Icc (-r) r×ˢIcc (-r) r,v (staticEdgeOrbitChart t0 upper p)=p.1*g p)∧
      (∀k:ℝ,0<k→IntegrableOn (fun z=>|lift4 Qe z|^k) Z)∧
      IntegrableOn (lift4 (fun p=>Qe p*g p)) Z∧
      HasH1GradOn Z (lift4 g) (fun i=>partialDeriv i (lift4 g))∧
      (scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn Z
        (lift4 (fun p=>Qe p*g p)) (lift4 g) (fun i=>partialDeriv i (lift4 g)):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  let Q:=fun z=>2*Λ*Dstar*Real.exp (2*σ z)
  let E:=staticEdgeOrbitChart t0 upper
  let φ:=E∘euclideanPlane
  let f:=v∘φ
  let fTan:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
  let g:=fun p:OrbitPlane=>edgeDensityQuotient fTan (microscopicEuclidean (p.2,p.1))
  let Qe:=Q∘E
  let o:=microscopicEuclidean (t0,cornerNormalOffset upper)
  let P:=microscopicEuclideanCLM.comp ((cornerNormalCLM upper).comp euclideanPlane)
  have φeq(z:E₂):φ z=o+P z:=by
    change staticEdgeOrbitChart t0 upper (euclideanPlane z)=_
    rw [staticEdgeOrbitChart_coords,euclideanPlane_apply]
    ext i
    fin_cases i <;> cases upper <;> simp [o,P,cornerNormalCLM,cornerNormalOffset,cornerNormalSign,microscopicEuclideanCLM,microscopicEuclidean,euclideanPlane_apply,sub_eq_add_neg]
  have hPN(z:E₂):‖P z‖=‖z‖:=by
    have h:‖P z‖^2=‖z‖^2:=by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
      cases upper <;> simp [P,cornerNormalCLM,cornerNormalSign,microscopicEuclideanCLM,euclideanPlane_apply] <;> ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hPnorm:‖P‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul,hPN]
  have hdist(x y:E₂):dist (φ x) (φ y)=dist x y:=by
    rw [dist_eq_norm,dist_eq_norm,φeq,φeq]
    rw [show (o+P x)-(o+P y)=P x-P y by abel,←map_sub,hPN]
  have hφs:ContDiff ℝ ∞ φ:=(staticEdgeOrbitChart_smooth t0 upper).comp euclideanPlane.contDiff
  have hφd(z:E₂):HasFDerivAt φ P z:=by
    rw [show φ=fun z=>o+P z from funext φeq]
    exact P.hasFDerivAt.const_add o
  let r₀:=min (ρ/4) (Real.pi/8)
  obtain ⟨hTan,hfac,hzeroD,hgH,hgc,hgeven,hgb⟩:=
    cornerStatic_edge_density_quotient_at_radius v hv hzero hodd₀ hodd₁ hc hC hsine t0 upper hρ hρV hH
  let r:=r₀
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrπ:r≤Real.pi/4:=(min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hr₀':r≤r₀:=le_rfl
  let K:=cornerPackedRect (-r) r (-r) r
  let K₀:=cornerPackedRect (-r₀) r₀ (-r₀) r₀
  let Ω:=φ⁻¹'V
  let B:=Icc (-r) r×ˢIcc (-r) r
  let A:=Icc (0:ℝ) r×ˢ Icc (-r) r
  let W:=Ioo (0:ℝ) r×ˢ Ioo (-r) r
  let Z:=radialOpenCylinder4 r (-r) r
  let Zp:=radialOpenCylinder4OffAxis r (-r) r
  have hW:IsOpen W:=isOpen_Ioo.prod isOpen_Ioo
  have hΩ:IsOpen Ω:=(nativeCornerStrip_open _ _).preimage hφs.continuous
  have hKball(z:E₂)(hz:z∈K):φ z∈closedBall o ρ:=by
    rw [mem_closedBall,dist_eq_norm,φeq,add_sub_cancel_left,hPN]
    have hn:‖z‖≤|z 0|+|z 1|:=by
      rw [←microscopicEuclidean_leftInv z]
      exact microscopicEuclidean_norm_le _
    exact hn.trans (by
      have h0:=abs_le.mpr hz.1
      have h1:=abs_le.mpr hz.2
      have hrρ:r≤ρ/4:=min_le_left _ _
      linarith)
  have hK:K⊆Ω:=fun z hz=>hρV (hKball z hz)
  have hf:ContDiffOn ℝ 1 f Ω:=hv.comp (hφs.of_le (by simp)).contDiffOn (fun z hz=>hz)
  have hfD(z:E₂)(hz:z∈K):fderiv ℝ f z=(fderiv ℝ v (φ z)).comp P:=
    (((hv.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hK hz))).differentiableAt (by norm_num)).hasFDerivAt.comp
      z (hφd z)).fderiv
  have hfH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ f) K:=by
    apply holder_from_dist
    intro x hx y hy
    have J:=hH.dist_le (hKball x hx) (hKball y hy)
    rw [hdist,dist_eq_norm] at J
    rw [dist_eq_norm,hfD x hx,hfD y hy,
      show ((fderiv ℝ v (φ x)).comp P)-((fderiv ℝ v (φ y)).comp P)=
        (fderiv ℝ v (φ x)-fderiv ℝ v (φ y)).comp P by ext w;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hPnorm).trans J)
  have hzF(t:ℝ)(_ht:t∈Icc (-r) r):f (microscopicEuclidean (0,t))=0:=by
    change v (E (euclideanPlane (microscopicEuclidean (0,t))))=0
    rw [microscopicEuclidean_plane]
    change v (staticEdgeOrbitChart t0 upper (0,t))=0
    rw [staticEdgeOrbitChart_coords]
    cases upper
    · exact (hzero (t0+t)).1
    · simpa using (hzero (t0+t)).2
  have hmapW(p:OrbitPlane)(hp:p∈W):E p∈U:=by
    change staticEdgeOrbitChart t0 upper p∈U
    rw [staticEdgeOrbitChart_coords]
    change 0<(if upper then Real.pi/2-p.1 else p.1)∧(if upper then Real.pi/2-p.1 else p.1)<Real.pi/2
    have hpos:=hp.1.1
    have hlt:=hp.1.2
    cases upper
    · change 0<p.1∧p.1<Real.pi/2
      constructor <;> linarith [Real.pi_pos]
    · change 0<Real.pi/2-p.1∧Real.pi/2-p.1<Real.pi/2
      constructor <;> linarith [Real.pi_pos]
  have hfpos:ContDiffOn ℝ ∞ f {z:E₂|z 0∈Ioo 0 r∧z 1∈Ioo (-r) r}:=
    hvSmooth.comp hφs.contDiffOn (fun z hz=>hmapW (euclideanPlane z) hz)
  have hB₀(p:OrbitPlane)(hp:p∈B):microscopicEuclidean (p.2,p.1)∈K₀:=by
    have h₀:=hp.1
    have h₁:=hp.2
    exact ⟨⟨(neg_le_neg hr₀').trans h₁.1,h₁.2.trans hr₀'⟩,⟨(neg_le_neg hr₀').trans h₀.1,h₀.2.trans hr₀'⟩⟩
  have hgC:ContinuousOn g B:=
    hgc.comp (microscopicEuclidean_smooth.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn hB₀
  have hgB(p:OrbitPlane)(hp:p∈B):4*c/Real.pi≤g p∧g p≤2*C:=hgb _ (hB₀ p hp)
  have hfactor(p:OrbitPlane)(hp:p∈B):v (E p)=p.1*g p:=by
    have J:=hfac (microscopicEuclidean (p.2,p.1)) (hB₀ p hp)
    change v (staticEdgeOrbitChart t0 upper p)=p.1*g p
    rw [staticEdgeOrbitChart_coords]
    exact J
  have hWB:W⊆B:=fun p hp=>⟨⟨by linarith [hp.1.1],hp.1.2.le⟩,Ioo_subset_Icc_self hp.2⟩
  have hAB:A⊆B:=fun p hp=>⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2⟩
  let g₀:=fun p:OrbitPlane=>f (microscopicEuclidean p)/p.1
  have hgEq:EqOn g₀ g W:=by
    intro p hp
    change v (E (euclideanPlane (microscopicEuclidean p)))/p.1=g p
    rw [microscopicEuclidean_plane,hfactor p (hWB hp)]
    field_simp [hp.1.1.ne']
  have hbound(p:OrbitPlane)(hp:p∈W):|f (microscopicEuclidean p)/p.1|≤2*C:=by
    change |g₀ p|≤_
    rw [hgEq hp,abs_of_nonneg (le_trans (by positivity:0≤4*c/Real.pi) (hgB p (hWB hp)).1)]
    exact (hgB p (hWB hp)).2
  have hen:=staticDensity_radialLift4_finite_energy hr hΩ hK hf hfpos hfH hzF
    (show 0≤2*C by positivity) hbound
  have hQe0(p:OrbitPlane):0≤Qe p:=by
    change 0≤2*Λ*Dstar*Real.exp (2*σ (E p))
    positivity
  have hQec:ContinuousOn Qe W:=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hσ.continuousOn))).comp (staticEdgeOrbitChart_smooth t0 upper).continuous.continuousOn hmapW
  have hAmap:A⊆(staticEdgeOrbitEquiv t0 upper)⁻¹'cornerPackedRect (t0-r) (t0+r) 0 (Real.pi/2):=by
    intro p hp
    rw [Set.mem_preimage,staticEdgeOrbitEquiv_apply,staticEdgeOrbitChart_coords]
    change t0+p.2∈Icc (t0-r) (t0+r)∧
      (if upper then Real.pi/2-p.1 else p.1)∈Icc 0 (Real.pi/2)
    have h1:=hp.1.1
    have h2:=hp.1.2
    refine ⟨⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩,?_⟩
    cases upper
    · change 0≤p.1∧p.1≤Real.pi/2
      constructor <;> linarith [Real.pi_pos]
    · change 0≤Real.pi/2-p.1∧Real.pi/2-p.1≤Real.pi/2
      constructor <;> linarith [Real.pi_pos]
  have hQeI(k:ℝ)(hk:0<k):IntegrableOn (fun p=>|Qe p|^k) A:=by
    have J:=((staticEdgeOrbitEquiv_preserving t0 upper).integrableOn_comp_preimage
      (staticEdgeOrbitEquiv t0 upper).measurableEmbedding).mpr (hQmom k hk (t0-r) (t0+r))
    have I:=J.mono_set hAmap
    apply I.congr_fun _ (measurableSet_Icc.prod measurableSet_Icc)
    intro p hp
    change |2*Λ*Dstar*Real.exp (2*σ (staticEdgeOrbitEquiv t0 upper p))|^k=_
    rw [staticEdgeOrbitEquiv_apply]
    rfl
  have hQlift(k:ℝ)(hk:0<k):IntegrableOn (fun z=>|lift4 Qe z|^k) Z:=
    radialLift4_halfRect_integrable hr
      (hQec.abs.rpow_const (fun _ _=>Or.inr hk.le)) (hQeI k hk)
  have hQeI1:IntegrableOn Qe A:=by
    have J:=hQeI 1 one_pos
    simpa only [Real.rpow_one,abs_of_nonneg (hQe0 _)] using J
  have hFg:IntegrableOn (fun p=>Qe p*g p) A:=by
    have hm:MeasurableSet A:=measurableSet_Icc.prod measurableSet_Icc
    apply (hQeI1.norm.const_mul (2*C)).mono'
      (hQeI1.aestronglyMeasurable.mul ((hgC.mono hAB).aestronglyMeasurable hm))
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure OrbitPlane)) hm] with p hp
    change ‖Qe p*g p‖≤2*C*‖Qe p‖
    simp only [norm_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0≤g p from
      le_trans (by positivity : 0≤4*c/Real.pi) (hgB p (hAB hp)).1),mul_comm (2*C)]
    exact mul_le_mul_of_nonneg_left (hgB p (hAB hp)).2 (abs_nonneg _)
  have hF4:IntegrableOn (lift4 (fun p=>Qe p*g p)) Z:=
    radialLift4_halfRect_integrable hr (hQec.mul (hgC.mono hWB)) hFg
  have hforbit:ContDiffOn ℝ ∞ (v∘E) W:=
    hvSmooth.comp (staticEdgeOrbitChart_smooth t0 upper).contDiffOn hmapW
  have hEorbit(p:OrbitPlane)(hp:p∈W):conformalLaplacian 1 (v∘E) p= -Qe p*(v∘E) p:=by
    have H:=staticEdgeOrbit_conductivity t0 upper (nativeCornerStrip_open _ _)
      (q:=fun _=>1) contDiffOn_const hvSmooth (hmapW p hp)
    have hs:=hforbit.contDiffAt (hW.mem_nhds hp)
    change conformalDiv 1 (fun _=>1) (v∘E) p=conductivityDiv (fun _=>1) v (E p) at H
    rw [orbDiv1_eq contDiffAt_const hs] at H
    simp only [one_mul] at H
    have HL:conformalLaplacian 1 (v∘E) p=orbD 0 (orbD 0 (v∘E)) p+orbD 1 (orbD 1 (v∘E)) p:=by
      change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (v∘E)) p+orbD 1 (orbD 1 (v∘E)) p=_
      norm_num
    rw [HL,H]
    unfold conductivityDiv
    simp only [one_mul]
    rw [←euclidean_laplacian_eq_partial_sum (hvSmooth.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hmapW p hp)))]
    exact hEq _ (hmapW p hp)
  obtain ⟨hg₀,_,hPDE₀⟩:=staticDensity_off_axis_radial_equation hW (fun _ hp=>hp.1.1) hforbit hEorbit
  have hgdef:(fun p:OrbitPlane=>(v∘E) p/p.1)=g₀:=by
    funext p
    simp only [g₀,f,φ,Function.comp_apply,microscopicEuclidean_plane]
  rw [hgdef] at hg₀ hPDE₀
  have hZp:IsOpen Zp:=radialOpenCylinder4OffAxis_open _ _ _
  have hmapZ(p:E₄)(hp:p∈Zp):radialPoint4 p∈W:=
    ⟨⟨norm_pos_iff.mpr hp.2,hp.1.1⟩,hp.1.2⟩
  have hGerm(z:E₄)(hz:z∈Zp):lift4 g₀=ᶠ[𝓝 z]lift4 g:=by
    filter_upwards [(hW.preimage radialPoint4_continuous).mem_nhds (hmapZ z hz)] with w hw
    exact hgEq hw
  have hgs:ContDiffOn ℝ ∞ (lift4 g) Zp:=by
    intro z hz
    have H:ContDiffAt ℝ ∞ (lift4 g₀) z:=(hPDE₀ z (hmapZ z hz)).1
    exact (H.congr_of_eventuallyEq (hGerm z hz).symm).contDiffWithinAt
  have hPDE(z:E₄)(hz:z∈Zp):Δ (lift4 g) z= -(lift4 (fun p=>Qe p*g p) z):=by
    have H:=hPDE₀ z (hmapZ z hz)
    rw [←(InnerProductSpace.laplacian_congr_nhds (hGerm z hz)).eq_of_nhds,H.2]
    change -(Qe (radialPoint4 z)*g₀ (radialPoint4 z))= -(Qe (radialPoint4 z)*g (radialPoint4 z))
    rw [hgEq (hmapZ z hz)]
  have hValueEq:lift4 g₀=ᵐ[volume.restrict Z]lift4 g:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) (radialOpenCylinder4_open _ _ _).measurableSet,
      ae_restrict_of_ae radialProj4_ae_ne_zero] with z hz hn
    exact hgEq (hmapZ z ⟨hz,hn⟩)
  have hGradEq:gradSq (lift4 g₀)=ᵐ[volume.restrict Z]gradSq (lift4 g):=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) (radialOpenCylinder4_open _ _ _).measurableSet,
      ae_restrict_of_ae radialProj4_ae_ne_zero] with z hz hn
    unfold gradSq partialDeriv
    rw [(hGerm z ⟨hz,hn⟩).fderiv_eq]
  have hE0:IntegrableOn (fun z=>(lift4 g z)^2) Z:=hen.1.congr (hValueEq.mono fun z hz=>congrArg (fun x:ℝ=>x^2) hz)
  have hE1:IntegrableOn (gradSq (lift4 g)) Z:=hen.2.congr hGradEq
  have HW:=radialOpenCylinder4_axis_weak_solution hr (by linarith: -r<r)
    (lift4 g) (lift4 (fun p=>Qe p*g p)) hgs hE0 hE1 hF4 hPDE
  exact ⟨hgC,hgB,hfactor,hQlift,hF4,HW.1,HW.2⟩

/-- The actual continuous density coefficient at either static
edge, in its true normal-first chart. The quotient is the existing
integral normal derivative, including at zero normal distance. -/
theorem cornerStatic_edge_density_radial_weak
    {Λ Dstar:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(v σ:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hvSmooth:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hHolder:∀c∈nativeCornerStrip (-(Real.pi/2)) Real.pi,
      ∃r>0,closedBall c r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧∃H:ℝ≥0,
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hEq:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -(2*Λ*Dstar*Real.exp (2*σ z))*v z)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,
      IntegrableOn (fun z=>|2*Λ*Dstar*Real.exp (2*σ z)|^k) (cornerPackedRect a b 0 (Real.pi/2)))
    (t0:ℝ)(upper:Bool):
    ∃r>0,r≤Real.pi/4∧
      let fTan:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
      let g:=fun p:OrbitPlane=>edgeDensityQuotient fTan (microscopicEuclidean (p.2,p.1))
      let Qe:=fun p:OrbitPlane=>2*Λ*Dstar*Real.exp (2*σ (staticEdgeOrbitChart t0 upper p))
      let Z:=radialOpenCylinder4 r (-r) r
      ContinuousOn g (Icc (-r) r×ˢIcc (-r) r)∧
      (∀p∈Icc (-r) r×ˢIcc (-r) r,4*c/Real.pi≤g p∧g p≤2*C)∧
      (∀p∈Icc (-r) r×ˢIcc (-r) r,v (staticEdgeOrbitChart t0 upper p)=p.1*g p)∧
      (∀k:ℝ,0<k→IntegrableOn (fun z=>|lift4 Qe z|^k) Z)∧
      IntegrableOn (lift4 (fun p=>Qe p*g p)) Z∧
      HasH1GradOn Z (lift4 g) (fun i=>partialDeriv i (lift4 g))∧
      (scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn Z
        (lift4 (fun p=>Qe p*g p)) (lift4 g) (fun i=>partialDeriv i (lift4 g)):=by
  let o:=microscopicEuclidean (t0,cornerNormalOffset upper)
  have ho:o∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    change -(Real.pi/2)<cornerNormalOffset upper∧cornerNormalOffset upper<Real.pi
    cases upper <;> simp [cornerNormalOffset] <;> linarith [Real.pi_pos]
  obtain ⟨ρ,hρ,hρV,H,hH⟩:=hHolder o ho
  refine ⟨min (ρ/4) (Real.pi/8),lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans (by linarith [Real.pi_pos]),?_⟩
  exact cornerStatic_edge_density_radial_weak_at_radius hΛ hD v σ hv hvSmooth hσ hzero hodd₀ hodd₁ hc hC
    hsine hEq hQmom t0 upper hρ hρV hH

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
