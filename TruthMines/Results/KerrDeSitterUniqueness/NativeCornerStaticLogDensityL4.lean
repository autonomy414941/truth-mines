/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedDensityC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeDensityRadialWeak
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialWeak
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! # The actual logarithmic density extension at a static edge

After the even normal quotient has its true C¹,4/5 regularity,
the logarithm has a genuine signed C¹ extension. Its normal drift
has fourth power controlled by the integrable one-dimensional
power d^(-4/5). No regularity of the conformal field is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem unitConformalDot_sq (f:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot 1 f f p=(orbD 0 f p)^2+(orbD 1 f p)^2:=by
  change (1:ℝ)⁻¹^2*(orbD 0 f p*orbD 0 f p)+orbD 1 f p*orbD 1 f p=_
  norm_num
  ring

private theorem logDensity_normalPower_integrable {a:ℝ}(ha:0<a):
    IntegrableOn (fun p:OrbitPlane=>p.1^(-(4/5):ℝ)) (Icc 0 a×ˢIcc (-a) a):=by
  have h1:IntegrableOn (fun d:ℝ=>d^(-(4/5):ℝ)) (Icc 0 a):=by
    rw [IntegrableOn,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr (by norm_num)
  let ν:=(volume:Measure ℝ).restrict (Icc (-a) a)
  let :IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict]
  exact h1.comp_fst ν

private theorem fourth_sum_bound (u v w:ℝ):
    (u+v+w)^4≤27*(u^4+v^4+w^4):=by
  have h1:(u+v+w)^2≤3*(u^2+v^2+w^2):=by nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
  have h2:(u^2+v^2+w^2)^2≤3*(u^4+v^4+w^4):=by
    nlinarith [sq_nonneg (u^2-v^2),sq_nonneg (u^2-w^2),sq_nonneg (v^2-w^2)]
  calc
    _=((u+v+w)^2)^2:=by ring
    _≤(3*(u^2+v^2+w^2))^2:=pow_le_pow_left₀ (sq_nonneg _) h1 2
    _=9*(u^2+v^2+w^2)^2:=by ring
    _≤_:=by linarith [mul_le_mul_of_nonneg_left h2 (by norm_num:0≤(9:ℝ))]

/-- The actual signed logarithmic normal coefficient on either static
edge. Its positive-side Laplacian is a genuine fourth-integrable
source, using the established 4/5 Hölder normal derivative. -/
theorem cornerStatic_log_density_extension {Λ Dstar r c C:ℝ}
    (hr:0<r)(hrπ:r≤Real.pi/8)(hc:0<c)(hC:0≤C)
    (v σ:E₂→ℝ)(t0:ℝ)(upper:Bool)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hEq:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hQmom:∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^(4:ℝ))
      (cornerPackedRect a b 0 (Real.pi/2)))
    (hfactor:∀p∈Icc (-r) r×ˢ Icc (-r) r,
      v (staticEdgeOrbitChart t0 upper p)=p.1*staticEdgeCoefficient v t0 upper p)
    (haxis:∀s∈Icc (-r) r,staticEdgeCoefficient v t0 upper (0,s)=cornerInwardDerivative v upper (t0+s))
    (hf:ContDiffOn ℝ 1 (signedRadialDensity (staticEdgeCoefficient v t0 upper)) (ball (0:E₂) (r/8)))
    (hpos:∀z∈closedBall (0:E₂) (r/16),
      4*c/Real.pi≤signedRadialDensity (staticEdgeCoefficient v t0 upper) z∧
      signedRadialDensity (staticEdgeCoefficient v t0 upper) z≤2*C)
    (hzero:∀s:ℝ,|s|≤r/16→partialDeriv 0 (signedRadialDensity (staticEdgeCoefficient v t0 upper))
      (microscopicEuclidean (0,s))=0)
    {K:ℝ≥0}(hHolder:HolderOnWith K (4/5:ℝ≥0)
      (fderiv ℝ (signedRadialDensity (staticEdgeCoefficient v t0 upper))) (closedBall (0:E₂) (r/16))):
    let a:=r/64
    let gp:=staticEdgeCoefficient v t0 upper
    let G:=fun p=>Real.log (gp p)
    let Qe:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t0 upper
    let W:=Ioo 0 a×ˢ Ioo (-a) a
    let A:=Icc 0 a×ˢ Icc (-a) a
    ContDiffOn ℝ 1 (fun z=>Real.log (signedRadialDensity gp z)) (ball (0:E₂) (r/16))∧
    (∀s∈Icc (-a) a,G (0,s)=Real.log (cornerInwardDerivative v upper (t0+s)))∧
    (∀s∈Icc (-a) a,partialDeriv 0 (fun z=>Real.log (signedRadialDensity gp z))
        (microscopicEuclidean (0,s))=0)∧
    ContDiffOn ℝ ∞ G W∧
    (∀p∈W,conformalLaplacian 1 G p= -Qe p-(2/p.1)*orbD 0 G p-conformalDot 1 G G p)∧
    (∃L≥0,∀p∈W,|orbD 0 G p|≤L*p.1^(4/5:ℝ))∧
    IntegrableOn (fun p=>|conformalLaplacian 1 G p|^4) A:=by
  intro a gp G Qe W A
  let E:=staticEdgeOrbitChart t0 upper
  let f:=signedRadialDensity gp
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let D:=closedBall (0:E₂) (r/16)
  let m:=4*c/Real.pi
  have ha:0<a:=by unfold a;positivity
  have har:a≤r:=by unfold a;linarith
  have hm:0<m:=by unfold m;positivity
  have hW:IsOpen W:=isOpen_Ioo.prod isOpen_Ioo
  have hWA:W⊆A:=fun p hp=>⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have hAr:A⊆Icc (-r) r×ˢIcc (-r) r:=fun p hp=>⟨⟨by linarith [hp.1.1],hp.1.2.trans har⟩,
    ⟨(neg_le_neg har).trans hp.2.1,hp.2.2.trans har⟩⟩
  have hD(p:OrbitPlane)(hp:p∈A):microscopicEuclidean p∈D:=by
    rw [mem_closedBall,dist_zero_right]
    apply (microscopicEuclidean_norm_le p).trans
    rw [abs_of_nonneg hp.1.1]
    have h:=abs_le.mpr hp.2
    have hp₁:p.1≤a:=hp.1.2
    dsimp [a] at hp₁ h ⊢
    linarith
  have hD0(s:ℝ)(hs:s∈Icc (-a) a):microscopicEuclidean (0,s)∈D:=
    hD (0,s) ⟨⟨le_rfl,ha.le⟩,hs⟩
  have hDsub:D⊆ball (0:E₂) (r/8):=closedBall_subset_ball (by linarith)
  have hgpos(p:OrbitPlane)(hp:p∈A):m≤gp p:=(hpos _ (hD p hp)).1
  have hfC:ContDiffOn ℝ 1 f (ball (0:E₂) (r/8)):=hf
  have hSigned:ContDiffOn ℝ 1 (fun z=>Real.log (f z)) (ball (0:E₂) (r/16)):=by
    apply (hfC.mono (ball_subset_ball (by linarith))).log
    intro z hz
    exact (hm.trans_le (hpos z (ball_subset_closedBall hz)).1).ne'
  have haxisLog(s:ℝ)(hs:s∈Icc (-a) a):G (0,s)=Real.log (cornerInwardDerivative v upper (t0+s)):=by
    change Real.log (gp (0,s))=_
    rw [show gp (0,s)=_ from haxis s ⟨(neg_le_neg har).trans hs.1,hs.2.trans har⟩]
  have haxisDer(s:ℝ)(hs:s∈Icc (-a) a):
      partialDeriv 0 (fun z=>Real.log (f z)) (microscopicEuclidean (0,s))=0:=by
    let z:=microscopicEuclidean (0,s)
    have hd: DifferentiableAt ℝ f z:=(hfC.contDiffAt (isOpen_ball.mem_nhds (hDsub (hD0 s hs)))).differentiableAt one_ne_zero
    have hne:(f z)≠0:=(hm.trans_le (hpos z (hD0 s hs)).1).ne'
    unfold partialDeriv
    rw [(hd.hasFDerivAt.log hne).fderiv]
    have hz:=hzero s ((abs_le.mpr hs).trans (by unfold a;linarith))
    change fderiv ℝ f z (stdBasis 0)=0 at hz
    simp [hz,smul_apply]
  have hmapW:MapsTo E W U:=by
    intro p hp
    change staticEdgeOrbitChart t0 upper p∈U
    rw [staticEdgeOrbitChart_coords]
    change 0<(if upper then Real.pi/2-p.1 else p.1)∧(if upper then Real.pi/2-p.1 else p.1)<Real.pi/2
    have hp0:=hp.1.1
    have hp1:=hp.1.2
    cases upper
    · change 0<p.1∧p.1<Real.pi/2
      exact ⟨hp0,by linarith [Real.pi_pos]⟩
    · change 0<Real.pi/2-p.1∧Real.pi/2-p.1<Real.pi/2
      exact ⟨by linarith [Real.pi_pos],by linarith⟩
  have hforbit:ContDiffOn ℝ ∞ (v∘E) W:=
    hv.comp (staticEdgeOrbitChart_smooth t0 upper).contDiffOn hmapW
  have hEorbit(p:OrbitPlane)(hp:p∈W):conformalLaplacian 1 (v∘E) p= -Qe p*(v∘E) p:=by
    have H:=staticEdgeOrbit_conductivity t0 upper (nativeCornerStrip_open _ _)
      (q:=fun _=>1) contDiffOn_const hv (hmapW hp)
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
    rw [←euclidean_laplacian_eq_partial_sum (hv.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hmapW hp)))]
    exact hEq _ (hmapW hp)
  obtain ⟨hg₀,hPDE₀,_⟩:=staticDensity_off_axis_radial_equation hW (fun _ hp=>hp.1.1) hforbit hEorbit
  let g₀:=fun p:OrbitPlane=>(v∘E) p/p.1
  have hge:EqOn gp g₀ W:=by
    intro p hp
    change gp p=v (E p)/p.1
    rw [show v (E p)=p.1*gp p from hfactor p (hAr (hWA hp))]
    field_simp [hp.1.1.ne']
  have hgs:ContDiffOn ℝ ∞ gp W:=hg₀.congr hge
  have hPDE(p:OrbitPlane)(hp:p∈W):conformalLaplacian 1 gp p+(2/p.1)*orbD 0 gp p= -Qe p*gp p:=by
    have hGerm:gp=ᶠ[𝓝 p]g₀:=hge.eventuallyEq_of_mem (hW.mem_nhds hp)
    rw [flat_lap_germ 1 hGerm,show orbD 0 gp p=orbD 0 g₀ p by unfold orbD;rw [hGerm.fderiv_eq],hge hp]
    exact hPDE₀ p hp
  have hGs:ContDiffOn ℝ ∞ G W:=hgs.log (fun p hp=>(hm.trans_le (hgpos p (hWA hp))).ne')
  have hLog(i:Fin 2)(p:OrbitPlane)(hp:p∈W):orbD i G p=orbD i gp p/gp p:=by
    have hdiff: DifferentiableAt ℝ gp p:=(hgs.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
    change fderiv ℝ (fun w=>Real.log (gp w)) p (planarBasis i)=_
    rw [(hdiff.hasFDerivAt.log (hm.trans_le (hgpos p (hWA hp))).ne').fderiv]
    simp [orbD,div_eq_mul_inv,mul_comm]
  have hGPeq(p:OrbitPlane)(hp:p∈W):
      conformalLaplacian 1 G p= -Qe p-(2/p.1)*orbD 0 G p-conformalDot 1 G G p:=by
    have hn:gp p≠0:=(hm.trans_le (hgpos p (hWA hp))).ne'
    have H:=hPDE p hp
    rw [show G=(fun w=>Real.log (gp w)) from rfl,scalar_log_lap 1 (hgs.contDiffAt (hW.mem_nhds hp)) hn,
      unitConformalDot_sq gp,unitConformalDot_sq G,hLog 0 p hp,hLog 1 p hp,
      show conformalLaplacian 1 gp p= -Qe p*gp p-(2/p.1)*orbD 0 gp p by linarith only [H]]
    field_simp [hn,hp.1.1.ne']
    <;> ring
  have hdf:ContinuousOn (fderiv ℝ f) D:=
    (hfC.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hDsub
  obtain ⟨M,hM⟩:=isCompact_closedBall (0:E₂) (r/16)|>.exists_bound_of_continuousOn hdf
  have hM0:0≤max M 0:=le_max_right _ _
  have hnorm(p:OrbitPlane)(hp:p∈A):‖fderiv ℝ f (microscopicEuclidean p)‖≤max M 0:=
    (hM _ (hD p hp)).trans (le_max_left _ _)
  have hDer(i:Fin 2)(p:OrbitPlane)(hp:p∈A):
      orbD i gp p=partialDeriv i f (microscopicEuclidean p):=by
    have E:gp=f∘microscopicEuclidean:=by funext p;rfl
    rw [E,retainedPacked_orbD_at
      ((hfC.contDiffAt (isOpen_ball.mem_nhds (hDsub (hD p hp)))).differentiableAt one_ne_zero)]
  let L:ℝ:=(K:ℝ)/m
  let B:ℝ:=max M 0/m
  have hL:0≤L:=by unfold L;positivity
  have hB:0≤B:=by unfold B;positivity
  have hNormal(p:OrbitPlane)(hp:p∈W):
      |orbD 0 G p|≤L*p.1^(4/5:ℝ):=by
    let z:=microscopicEuclidean p
    let z₀:=microscopicEuclidean (0,p.2)
    have hpA:=hWA hp
    have Hz:=hHolder.dist_le (hD p hpA) (hD0 p.2 hpA.2)
    have hd:dist z z₀≤p.1:=by
      rw [dist_eq_norm,show z-z₀=microscopicEuclidean (p.1,0) by
        ext i;fin_cases i <;> simp [z,z₀,microscopicEuclidean]]
      exact (microscopicEuclidean_norm_le (p.1,0)).trans_eq (by simp [abs_of_pos hp.1.1])
    rw [dist_eq_norm] at Hz
    have HD:‖fderiv ℝ f z-fderiv ℝ f z₀‖≤(K:ℝ)*p.1^(4/5:ℝ):=by
      apply Hz.trans
      norm_num only [NNReal.coe_div,NNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd (by norm_num)) K.coe_nonneg
    have h0:partialDeriv 0 f z₀=0:=hzero p.2 ((abs_le.mpr hpA.2).trans (by unfold a;linarith))
    have hV:|orbD 0 gp p|≤(K:ℝ)*p.1^(4/5:ℝ):=by
      rw [hDer 0 p hpA]
      have H:|(fderiv ℝ f z-fderiv ℝ f z₀) (stdBasis 0)|=|partialDeriv 0 f z|:=by
        change |partialDeriv 0 f z-partialDeriv 0 f z₀|=_
        rw [h0,sub_zero]
      rw [←H]
      exact ((fderiv ℝ f z-fderiv ℝ f z₀).le_opNorm (stdBasis 0)).trans (by rw [norm_stdBasis,mul_one];exact HD)
    rw [hLog 0 p hp,abs_div,abs_of_nonneg (hm.trans_le (hgpos p hpA)).le]
    calc
      _≤((K:ℝ)*p.1^(4/5:ℝ))/m:=div_le_div₀ (mul_nonneg K.coe_nonneg (Real.rpow_nonneg hp.1.1.le _)) hV hm (hgpos p hpA)
      _=_:=by unfold L;ring
  have hGPbound(i:Fin 2)(p:OrbitPlane)(hp:p∈W):|orbD i G p|≤B:=by
    have hpA:=hWA hp
    have H:|orbD i gp p|≤max M 0:=by
      rw [hDer i p hpA]
      exact ((fderiv ℝ f (microscopicEuclidean p)).le_opNorm (stdBasis i)).trans
        (by rw [norm_stdBasis,mul_one];exact hnorm p hpA)
    rw [hLog i p hp,abs_div,abs_of_nonneg (hm.trans_le (hgpos p hpA)).le]
    exact div_le_div₀ hM0 H hm (hgpos p hpA)
  have hQ4:IntegrableOn (fun p=>|Qe p|^4) A:=by
    have H:=hQmom (t0-a) (t0+a)
    have J:IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^4)
        (cornerPackedRect (t0-a) (t0+a) 0 (Real.pi/2)):=by
      have E':(fun z:E₂=>|cornerStaticPotential Λ Dstar σ z|^4) =
          (fun z:E₂=>|cornerStaticPotential Λ Dstar σ z|^(4:ℝ)):=by
        funext z
        exact (Real.rpow_natCast _ 4).symm
      rw [E'];exact H
    change IntegrableOn ((fun z:E₂=>|cornerStaticPotential Λ Dstar σ z|^4)∘staticEdgeOrbitChart t0 upper)
      (Icc 0 a×ˢIcc (-a) a)
    apply staticEdge_integrableOn ha (by linarith [Real.pi_pos])
    apply J.mono_set
    intro z hz
    refine ⟨hz.1,?_⟩
    cases upper
    · have hzmax : z 1 ≤ Real.pi/4 := hz.2.2
      exact ⟨hz.2.1,by linarith [Real.pi_pos]⟩
    · have hzmin : Real.pi/4 ≤ z 1 := hz.2.1
      exact ⟨by linarith [Real.pi_pos],hz.2.2⟩
  let D0:=2*B^2
  have hD0:0≤D0:=by unfold D0;positivity
  have hDot(p:OrbitPlane)(hp:p∈W):|conformalDot 1 G G p|≤D0:=by
    rw [unitConformalDot_sq,abs_of_nonneg (by positivity)]
    have H0:=pow_le_pow_left₀ (abs_nonneg _) (hGPbound 0 p hp) 2
    have H1:=pow_le_pow_left₀ (abs_nonneg _) (hGPbound 1 p hp) 2
    rw [sq_abs] at H0 H1
    unfold D0
    linarith
  have hDrift(p:OrbitPlane)(hp:p∈W):|(2/p.1)*orbD 0 G p|≤(2*L)*p.1^(-(1/5):ℝ):=by
    have hN:0≤(2:ℝ)/p.1:=div_nonneg (by norm_num) hp.1.1.le
    rw [abs_mul,abs_of_nonneg hN]
    calc
      _≤(2/p.1)*(L*p.1^(4/5:ℝ)):=mul_le_mul_of_nonneg_left (hNormal p hp) hN
      _=2*L*(p.1^(4/5:ℝ)/p.1):=by ring
      _=_:=by rw [←Real.rpow_sub_one hp.1.1.ne',show (4/5:ℝ)-1= -(1/5) by norm_num]
  have hMajor(p:OrbitPlane)(hp:p∈W):
      |conformalLaplacian 1 G p|^4≤
        27*(|Qe p|^4+(2*L)^4*p.1^(-(4/5):ℝ)+D0^4):=by
    have H:|conformalLaplacian 1 G p|≤|Qe p| +(2*L)*p.1^(-(1/5):ℝ)+D0:=by
      rw [hGPeq p hp]
      calc
        _≤abs (-Qe p-(2/p.1)*orbD 0 G p)+abs (conformalDot 1 G G p):=abs_sub _ _
        _≤(abs (-Qe p)+abs ((2/p.1)*orbD 0 G p))+abs (conformalDot 1 G G p):=by gcongr;exact abs_sub _ _
        _≤_:=by
          rw [abs_neg]
          gcongr <;> first | exact hDrift p hp | exact hDot p hp
    calc
      _≤(|Qe p| +(2*L)*p.1^(-(1/5):ℝ)+D0)^4:=pow_le_pow_left₀ (abs_nonneg _) H 4
      _≤27*(|Qe p|^4+((2*L)*p.1^(-(1/5):ℝ))^4+D0^4):=
        fourth_sum_bound _ _ _
      _=_:=by
        have E:(p.1^(-(1/5):ℝ))^4=p.1^(-(4/5):ℝ):=by
          rw [←Real.rpow_natCast,←Real.rpow_mul hp.1.1.le]
          norm_num
        rw [mul_pow,E]
  let μ:=(volume:Measure OrbitPlane).restrict A
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hMajI:IntegrableOn (fun p=>27*(|Qe p|^4+(2*L)^4*p.1^(-(4/5):ℝ)+D0^4)) A:=
    ((hQ4.add ((logDensity_normalPower_integrable ha).const_mul ((2*L)^4))).add (integrable_const (D0^4))).const_mul 27
  have hGradS(i:Fin 2):ContDiffOn ℝ ∞ (orbD i G) W:=
    (hGs.fderiv_of_isOpen hW (m:=∞) (by simp)).clm_apply contDiffOn_const
  have hGrad2S(i:Fin 2):ContDiffOn ℝ ∞ (orbD i (orbD i G)) W:=
    ((hGradS i).fderiv_of_isOpen hW (m:=∞) (by simp)).clm_apply contDiffOn_const
  have hLapC:ContinuousOn (conformalLaplacian 1 G) W:=by
    have E:conformalLaplacian 1 G=fun p=>orbD 0 (orbD 0 G) p+orbD 1 (orbD 1 G) p:=by
      funext p
      change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 G) p+orbD 1 (orbD 1 G) p=_
      norm_num
    rw [E]
    exact (hGrad2S 0).continuousOn.add (hGrad2S 1).continuousOn
  have hmeas:Measurable (W.indicator (fun p=>|conformalLaplacian 1 G p|^4)):=by
    rw [show W.indicator (fun p=>|conformalLaplacian 1 G p|^4)=
      W.piecewise (fun p=>|conformalLaplacian 1 G p|^4) (fun _=>0) by
      funext p;by_cases hp:p∈W <;> simp [hp]]
    exact (hLapC.abs.pow 4).measurable_piecewise continuousOn_const hW.measurableSet
  have hInt:IntegrableOn (fun p=>|conformalLaplacian 1 G p|^4) A:=by
    apply hMajI.mono'
    · exact hmeas.aestronglyMeasurable.congr (by
        filter_upwards [staticHalfRect_ae_mem (r:=a)] with p hp
        exact indicator_of_mem hp _)
    · filter_upwards [staticHalfRect_ae_mem (r:=a)] with p hp
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hMajor p hp
  exact ⟨hSigned,haxisLog,haxisDer,hGs,hGPeq,⟨L,hL,hNormal⟩,hInt⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
