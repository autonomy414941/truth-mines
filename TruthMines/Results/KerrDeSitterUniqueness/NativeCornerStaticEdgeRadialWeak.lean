/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeNormalChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeDensityQuotient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularEdgeWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxisWeakSolution
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import Mathlib.Tactic

/-! # The actual regular edge fields as radial weak solutions

With the signed density and the genuine finite-energy and potential
moments of a static limit, the regular fields obey the scalar
three-dimensional conductivity equation in an actual cylinder.
The normal coefficient is the continuous positive quotient supplied
by the signed density. The equation across the null axis is weak;
no classical derivative or improved regularity at that axis is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal NNReal Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerStaticRegularField (v p:E₂→ℝ)(upper:Bool):E₂→ℝ:=
  if upper then p else fun z=>Real.log (v z)-p z

def cornerStaticPotential (Λ Dstar:ℝ)(σ:E₂→ℝ)(z:E₂):ℝ:=
  2*Λ*Dstar*Real.exp (2*σ z)

def staticEdgeDensityLast (v:E₂→ℝ)(t0:ℝ)(upper:Bool)(z:E₂):ℝ:=
  v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))

/-- The positive coefficient at the collapsed normal coordinate is
the signed-density quotient, including its continuous boundary value. -/
def staticEdgeCoefficient (v:E₂→ℝ)(t0:ℝ)(upper:Bool)(p:OrbitPlane):ℝ:=
  edgeDensityQuotient (staticEdgeDensityLast v t0 upper) (microscopicEuclidean (p.2,p.1))

private theorem staticHalfRect_ae_mem {r:ℝ} :
    ∀ᵐ p:OrbitPlane ∂volume.restrict (Icc 0 r×ˢ Icc (-r) r),p∈Ioo 0 r×ˢ Ioo (-r) r:=by
  have hx (t:ℝ):∀ᵐ p:OrbitPlane ∂volume,p.1≠t:=by
    rw [ae_iff]
    simp only [not_not]
    have E:{p:OrbitPlane|p.1=t}=({t}:Set ℝ)×ˢ (univ:Set ℝ):=by ext p;simp
    rw [E,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  have hy (t:ℝ):∀ᵐ p:OrbitPlane ∂volume,p.2≠t:=by
    rw [ae_iff]
    simp only [not_not]
    have E:{p:OrbitPlane|p.2=t}=(univ:Set ℝ)×ˢ ({t}:Set ℝ):=by ext p;simp
    rw [E,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
    ae_restrict_of_ae (hx 0),ae_restrict_of_ae (hx r),ae_restrict_of_ae (hy (-r)),
    ae_restrict_of_ae (hy r)] with p hp h0 hr h1 h2
  exact ⟨⟨lt_of_le_of_ne hp.1.1 h0.symm,lt_of_le_of_ne hp.1.2 hr⟩,
    ⟨lt_of_le_of_ne hp.2.1 h1.symm,lt_of_le_of_ne hp.2.2 h2⟩⟩

private theorem staticEdge_integrableOn {r t0:ℝ}{upper:Bool}{u:E₂→ℝ}
    (_hr:0<r)(hrπ:r≤Real.pi/4)
    (hI:IntegrableOn u (cornerPackedRect (t0-r) (t0+r)
      (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4))):
    IntegrableOn (u∘staticEdgeOrbitChart t0 upper) (Icc 0 r×ˢ Icc (-r) r):=by
  let E:=staticEdgeOrbitEquiv t0 upper
  have H:=((staticEdgeOrbitEquiv_preserving t0 upper).integrableOn_comp_preimage
    E.measurableEmbedding).2 hI
  have hsub:Icc (0:ℝ) r×ˢ Icc (-r) r ⊆ E ⁻¹'
      cornerPackedRect (t0-r) (t0+r) (if upper then Real.pi/4 else 0)
        (if upper then Real.pi/2 else Real.pi/4):=by
    intro p hp
    change E p∈cornerPackedRect (t0-r) (t0+r) (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
    rw [show E p=staticEdgeOrbitChart t0 upper p from staticEdgeOrbitEquiv_apply _ _ _,
      staticEdgeOrbitChart_coords]
    change (t0+p.2∈Icc (t0-r) (t0+r))∧
      (if upper then Real.pi/2-p.1 else p.1)∈Icc (if upper then Real.pi/4 else 0)
        (if upper then Real.pi/2 else Real.pi/4)
    constructor
    · exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    · cases upper
      · change p.1∈Icc 0 (Real.pi/4)
        exact ⟨hp.1.1,hp.1.2.trans hrπ⟩
      · change Real.pi/2-p.1∈Icc (Real.pi/4) (Real.pi/2)
        exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
  have he:u∘E=u∘staticEdgeOrbitChart t0 upper:=funext fun p=>by
    simp only [Function.comp_apply,E,staticEdgeOrbitEquiv_apply]
  rw [←he]
  exact H.mono_set hsub

private theorem staticRadialPoint_smoothAt {z:E₃}(hz:radialProj z≠0):
    ContDiffAt ℝ ∞ radialPoint z:=by
  have C:ContDiffAt ℝ ∞ (EuclideanSpace.proj (2:Fin 3):E₃→L[ℝ]ℝ) z:=
    (EuclideanSpace.proj (2:Fin 3):E₃→L[ℝ]ℝ).contDiff.contDiffAt
  exact (ContDiffAt.norm ℝ radialProj.contDiff.contDiffAt hz).prodMk C

private theorem staticRadialNormalLast_dist (x y:E₃):
    dist (microscopicEuclidean (x 2,‖radialProj x‖))
      (microscopicEuclidean (y 2,‖radialProj y‖))≤dist x y:=by
  rw [dist_eq_norm,dist_eq_norm]
  have H:=abs_norm_sub_norm_le (radialProj x) (radialProj y)
  rw [←map_sub] at H
  have Hsq:(‖radialProj x‖-‖radialProj y‖)^2≤‖radialProj (x-y)‖^2:=by
    nlinarith [abs_nonneg (‖radialProj x‖-‖radialProj y‖),sq_abs (‖radialProj x‖-‖radialProj y‖)]
  have E:‖microscopicEuclidean (x 2,‖radialProj x‖)-
      microscopicEuclidean (y 2,‖radialProj y‖)‖^2=
      (x 2-y 2)^2+(‖radialProj x‖-‖radialProj y‖)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  have E3:=radialSplit3_norm_sq (x-y)
  change ‖x-y‖^2=‖radialProj (x-y)‖^2+(x 2-y 2)^2 at E3
  nlinarith [norm_nonneg (microscopicEuclidean (x 2,‖radialProj x‖)-
      microscopicEuclidean (y 2,‖radialProj y‖)),norm_nonneg (x-y)]

/-- The genuine radial conductivity equation at the prescribed
radius of the signed density quotient proof. -/
theorem cornerStatic_regular_radial_weak_at_radius (v p σ:E₂→ℝ)
    {Λ Dstar c C:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(hc:0<c)(hC:0≤C)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0)
        (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧
      IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQInt:∀a b:ℝ,a<b→IntegrableOn (cornerStaticPotential Λ Dstar σ)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (t0:ℝ)(upper:Bool){ρ:ℝ}(hρ:0<ρ)
    (hρV:closedBall (microscopicEuclidean (t0,cornerNormalOffset upper)) ρ⊆
      nativeCornerStrip (-(Real.pi/2)) Real.pi)
    {H:ℝ≥0}(hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v)
      (closedBall (microscopicEuclidean (t0,cornerNormalOffset upper)) ρ)):
      let r:=min (ρ/4) (Real.pi/8)
      let E:=staticEdgeOrbitChart t0 upper
      let h:=cornerStaticRegularField v p upper∘E
      let g:=staticEdgeCoefficient v t0 upper
      let Q:=cornerStaticPotential Λ Dstar σ∘E
      let Z:=radialOpenCylinder r (-r) r
      let u:=lift3 h
      let coeff:=lift3 g
      let F:=lift3 (fun w=>g w*Q w/2)
      (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)∧
      HolderOnWith H (1/3:ℝ≥0) coeff Z∧
      IntegrableOn F Z∧
      HasH1GradOn Z u (fun i=>partialDeriv i u)∧
      (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F u (fun i=>partialDeriv i u):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let Reg:=cornerStaticRegularField v p upper
  let Pot:=cornerStaticPotential Λ Dstar σ
  let E:=staticEdgeOrbitChart t0 upper
  let h:=Reg∘E
  let g:=staticEdgeCoefficient v t0 upper
  let Q:=Pot∘E
  let f:=v∘E
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  let r:=min (ρ/4) (Real.pi/8)
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrπ:r≤Real.pi/4:=(min_le_right _ _).trans (by linarith [Real.pi_pos])
  obtain ⟨hfd,hfactor,haxis,hgH,hgC,heven,hbounds⟩:=
    cornerStatic_edge_density_quotient_at_radius v hv1 hzero hodd₀ hodd₁ hc hC hsine t0 upper hρ hρV hH
  let V:=Ioo (0:ℝ) r×ˢ Ioo (-r) r
  let K:=Icc (0:ℝ) r×ˢ Icc (-r) r
  let L:=cornerPackedRect (-r) r (-r) r
  let Z:=radialOpenCylinder r (-r) r
  have hV:IsOpen V:=isOpen_Ioo.prod isOpen_Ioo
  have hVK:V⊆K:=fun _ hx=>⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
  let swap:=fun w:OrbitPlane=>microscopicEuclidean (w.2,w.1)
  have swapS:ContDiff ℝ ∞ swap:=microscopicEuclidean_smooth.comp (contDiff_snd.prodMk contDiff_fst)
  have hswap:MapsTo swap K L:=by
    intro w hw
    change w.2∈Icc (-r) r ∧ w.1∈Icc (-r) r
    exact ⟨hw.2,⟨by linarith [hr,hw.1.1],hw.1.2⟩⟩
  have hfac(w:OrbitPlane)(hw:w∈K):f w=w.1*g w:=by
    have A:=hfactor (swap w) (hswap hw)
    rw [show f w=staticEdgeDensityLast v t0 upper (swap w) by
      simp only [f,Function.comp_apply,E,staticEdgeOrbitChart_coords,staticEdgeDensityLast,swap];rfl]
    exact A
  have hgB(w:OrbitPlane)(hw:w∈K):4*c/Real.pi≤g w∧g w≤2*C:=hbounds (swap w) (hswap hw)
  have hgK:ContinuousOn g K:=hgC.comp swapS.continuous.continuousOn hswap
  have hEsub:MapsTo E V U:=by
    intro w hw
    rw [show E w=staticEdgeOrbitChart t0 upper w from rfl,staticEdgeOrbitChart_coords]
    change 0<(if upper then Real.pi/2-w.1 else w.1)∧(if upper then Real.pi/2-w.1 else w.1)<Real.pi/2
    cases upper
    · change 0<w.1∧w.1<Real.pi/2
      exact ⟨hw.1.1,by linarith [hw.1.2,Real.pi_pos]⟩
    · change 0<Real.pi/2-w.1∧Real.pi/2-w.1<Real.pi/2
      exact ⟨by linarith [hw.1.2,Real.pi_pos],by linarith [hw.1.1]⟩
  have Es:ContDiff ℝ ∞ E:=staticEdgeOrbitChart_smooth _ _
  have hR:=cornerStatic_regularFields_divergence hU hv hp hpos hQ hP
  have hReg:ContDiffOn ℝ ∞ Reg U:=by
    cases upper
    · simpa only [Reg,cornerStaticRegularField,Bool.false_eq_true,ite_false] using hR.1
    · exact hp
  have hRegEq(z:E₂)(hz:z∈U):conductivityDiv v Reg z= -Pot z*v z/2:=by
    cases upper
    · simpa only [Reg,cornerStaticRegularField,Bool.false_eq_true,ite_false] using (hR.2 z hz).2.2
    · exact (hR.2 z hz).2.1
  have hs:ContDiffOn ℝ ∞ h V:=hReg.comp Es.contDiffOn hEsub
  have fs:ContDiffOn ℝ ∞ f V:=hv.comp Es.contDiffOn hEsub
  have Qs:ContDiffOn ℝ ∞ Q V:=
    ((contDiffOn_const.mul ((contDiffOn_const.mul hσ).exp)) : ContDiffOn ℝ ∞ Pot U).comp Es.contDiffOn hEsub
  have gs:ContDiffOn ℝ ∞ g V:=by
    apply (fs.div contDiff_fst.contDiffOn (fun w hw=>hw.1.1.ne')).congr
    intro w hw
    change g w=f w/w.1
    rw [hfac w (hVK hw)]
    field_simp [hw.1.1.ne']
  let wgt:=fun w:OrbitPlane=>w.1*g w
  have wgtS:ContDiffOn ℝ ∞ wgt V:=contDiff_fst.contDiffOn.mul gs
  have wgtEq(w:OrbitPlane)(hw:w∈V):conformalDiv 1 wgt h w= -Q w*f w/2:=by
    have Hf:=staticEdgeOrbit_conductivity t0 upper hU hv hReg (hEsub hw)
    have A:=hRegEq (E w) (hEsub hw)
    have eqf(i:Fin 2):(fun x=>wgt x*orbD i h x)=ᶠ[𝓝 w]
        fun x=>f x*orbD i h x:=by
      filter_upwards [hV.mem_nhds hw] with x hx
      rw [show wgt x=f x from (hfac x (hVK hx)).symm]
    have hd(i:Fin 2):orbD i (fun x=>wgt x*orbD i h x) w=orbD i (fun x=>f x*orbD i h x) w:=
      directional_congr _ (eqf i)
    rw [orbDiv1_eq (wgtS.contDiffAt (hV.mem_nhds hw)) (hs.contDiffAt (hV.mem_nhds hw)),
      hd 0,hd 1,
      ←orbDiv1_eq (fs.contDiffAt (hV.mem_nhds hw)) (hs.contDiffAt (hV.mem_nhds hw))]
    exact Hf.trans A
  have Henergy:=hE (t0-r) (t0+r) upper (by linarith)
  have hval:IntegrableOn (fun w=>(h w)^2) K:=staticEdge_integrableOn hr hrπ Henergy.1
  have hgi:IntegrableOn ((fun z=>‖planarGradient Reg z‖^2)∘E) K:=
    staticEdge_integrableOn hr hrπ Henergy.2
  have hgrad:IntegrableOn (fun w=>(orbD 0 h w)^2+(orbD 1 h w)^2) K:=by
    apply hgi.congr
    filter_upwards [staticHalfRect_ae_mem (r:=r)] with w hw
    change ‖planarGradient Reg (E w)‖^2=(orbD 0 h w)^2+(orbD 1 h w)^2
    rw [planarGradient_sq_eq_gradSq]
    exact (staticEdgeOrbit_gradSq t0 upper ((hReg.contDiffAt (hU.mem_nhds (hEsub hw))).differentiableAt (by simp))).symm
  have HQ:=hQInt (t0-r) (t0+r) (by linarith)
  have hQI:IntegrableOn Q K:=by
    apply staticEdge_integrableOn hr hrπ
    apply HQ.mono_set
    intro z hz
    refine ⟨hz.1,?_⟩
    cases upper
    · change z 1∈Icc 0 (Real.pi/2)
      have A:z 1∈Icc 0 (Real.pi/4):=hz.2
      exact ⟨A.1,by linarith [A.2,Real.pi_pos]⟩
    · change z 1∈Icc 0 (Real.pi/2)
      have A:z 1∈Icc (Real.pi/4) (Real.pi/2):=hz.2
      exact ⟨by linarith [A.1,Real.pi_pos],A.2⟩
  have Qpos(w:OrbitPlane):0<Q w:=by dsimp [Q,Pot,cornerStaticPotential];positivity
  let force:=fun w:OrbitPlane=>g w*Q w/2
  have forcePos(w:OrbitPlane)(hw:w∈K):0≤force w:=
    div_nonneg (mul_nonneg (le_trans (by positivity) (hgB w hw).1) (Qpos w).le) (by norm_num)
  have forceAbs:IntegrableOn (fun w=>|force w|) K:=by
    apply (hQI.const_mul C).mono'
    · have E:force=(g*Q)*(fun _:OrbitPlane=>(2:ℝ)⁻¹):=by funext w;unfold force;rw [div_eq_mul_inv];rfl
      rw [E]
      exact (((hgK.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mul
        hQI.aestronglyMeasurable).mul aestronglyMeasurable_const).norm
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with w hw
      rw [Real.norm_eq_abs,abs_abs,abs_of_nonneg (forcePos w hw)]
      dsimp [force]
      nlinarith [mul_le_mul_of_nonneg_right (hgB w hw).2 (Qpos w).le]
  have forceS:ContinuousOn force V:=(gs.continuousOn.mul Qs.continuousOn).div_const 2
  have hFI:= (radialLift3_halfRect_integrable hr forceS.abs (fun _=>abs_nonneg _) forceAbs).1
  have hGK:=radialLift3_halfRect_finite_energy hr hs hval hgrad
  have hradV(z:E₃)(hz:z∈radialOpenCylinderOffAxis r (-r) r):radialPoint z∈V:=
    ⟨⟨norm_pos_iff.mpr hz.2,hz.1.1⟩,hz.1.2⟩
  have hradK(z:E₃)(hz:z∈Z):radialPoint z∈K:=
    ⟨⟨norm_nonneg _,hz.1.le⟩,Ioo_subset_Icc_self hz.2⟩
  have hcoef(z:E₃)(hz:z∈Z):4*c/Real.pi≤lift3 g z∧lift3 g z≤2*C:=hgB _ (hradK z hz)
  have hF:IntegrableOn (lift3 force) Z:=by
    apply hFI.congr
    filter_upwards [ae_restrict_mem (radialOpenCylinder_open _ _ _).measurableSet] with z hz
    exact abs_of_nonneg (forcePos _ (hradK z hz))
  have hu3:ContDiffOn ℝ ∞ (lift3 h) (radialOpenCylinderOffAxis r (-r) r):=by
    intro z hz
    exact ((hs.contDiffAt (hV.mem_nhds (hradV z hz))).comp z (staticRadialPoint_smoothAt hz.2)).contDiffWithinAt
  have hg3:ContDiffOn ℝ ∞ (lift3 g) (radialOpenCylinderOffAxis r (-r) r):=by
    intro z hz
    exact ((gs.contDiffAt (hV.mem_nhds (hradV z hz))).comp z (staticRadialPoint_smoothAt hz.2)).contDiffWithinAt
  have hPDE(z:E₃)(hz:z∈radialOpenCylinderOffAxis r (-r) r):
      conductivityDiv (lift3 g) (lift3 h) z= -lift3 force z:=by
    have A:=radialLift3_weighted_flux_off_axis hV gs hs (hradV z hz) hz.2
    rw [wgtEq _ (hradV z hz),hfac _ (hVK (hradV z hz))] at A
    change -Q (radialPoint z)*(‖radialProj z‖*g (radialPoint z))/2=
      ‖radialProj z‖*conductivityDiv (lift3 g) (lift3 h) z at A
    apply (mul_left_cancel₀ (norm_pos_iff.mpr hz.2).ne')
    change ‖radialProj z‖*conductivityDiv (lift3 g) (lift3 h) z=
      ‖radialProj z‖*(-(g (radialPoint z)*Q (radialPoint z)/2))
    linear_combination -A
  have weak:=radialOpenCylinder_axis_weak_solution hr (by linarith : -r<r)
    (show 0≤2*C by positivity) (lift3 h) (lift3 g) (lift3 force) hu3 hg3
    (fun z hz=>by rw [abs_of_nonneg (le_trans (by positivity) (hcoef z hz.1).1)];exact (hcoef z hz.1).2)
    hGK.1 hGK.2.2.1 hF hPDE
  have hHold3:HolderOnWith H (1/3:ℝ≥0) (lift3 g) Z:=by
    intro x hx y hy
    have J:=hgH.dist_le (hswap (hradK x hx)) (hswap (hradK y hy))
    have J':dist (lift3 g x) (lift3 g y)≤(H:ℝ)*(dist x y)^((1/3:ℝ≥0):ℝ):=
      J.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (staticRadialNormalLast_dist x y) (by positivity)) H.coe_nonneg)
    rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ (show 0≤((1/3:ℝ≥0):ℝ) by positivity),
      ←ENNReal.coe_mul,ENNReal.coe_le_coe]
    exact_mod_cast J'
  exact ⟨hcoef,hHold3,hF,weak⟩

/-- Actual local conductivity reduction for either regular static
field. Finite energy and potential integrability remain explicit
inputs, as do the two genuine scalar equations in the open strip. -/
theorem cornerStatic_regular_radial_weak (v p σ:E₂→ℝ)
    {Λ Dstar c C:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(hc:0<c)(hC:0≤C)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hHolder:∀x∈nativeCornerStrip (-(Real.pi/2)) Real.pi,
      ∃r>0,closedBall x r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧∃H:ℝ≥0,
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall x r))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0)
        (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧
      IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQInt:∀a b:ℝ,a<b→IntegrableOn (cornerStaticPotential Λ Dstar σ)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (t0:ℝ)(upper:Bool):
    ∃r>0,r≤Real.pi/4∧∃H:ℝ≥0,
      let E:=staticEdgeOrbitChart t0 upper
      let h:=cornerStaticRegularField v p upper∘E
      let g:=staticEdgeCoefficient v t0 upper
      let Q:=cornerStaticPotential Λ Dstar σ∘E
      let Z:=radialOpenCylinder r (-r) r
      let u:=lift3 h
      let coeff:=lift3 g
      let F:=lift3 (fun w=>g w*Q w/2)
      (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)∧
      HolderOnWith H (1/3:ℝ≥0) coeff Z∧
      IntegrableOn F Z∧
      HasH1GradOn Z u (fun i=>partialDeriv i u)∧
      (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F u (fun i=>partialDeriv i u):=by
  let o:=microscopicEuclidean (t0,cornerNormalOffset upper)
  have ho:o∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    change -(Real.pi/2)<cornerNormalOffset upper∧cornerNormalOffset upper<Real.pi
    cases upper <;> simp [cornerNormalOffset] <;> linarith [Real.pi_pos]
  obtain ⟨ρ,hρ,hρV,H,hH⟩:=hHolder o ho
  refine ⟨min (ρ/4) (Real.pi/8),lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans (by linarith [Real.pi_pos]),H,?_⟩
  exact cornerStatic_regular_radial_weak_at_radius v p σ hΛ hD hc hC hv1 hzero hodd₀ hodd₁ hsine
    hv hp hσ hpos hQ hP hE hQInt t0 upper hρ hρV hH

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
