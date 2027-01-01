/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreFiniteEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAngularCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationScalarJets
import Mathlib.Tactic

/-! # Weak angular projection without boundary smoothness

The actual weighted flux is tested first on compactly supported
interior angular cutoffs. The two angular integrations by parts use
the exact Legendre equation. The two derivative-of-cutoff errors
vanish by the bounded weighted cutoff derivative and dominated
convergence with the true finite-energy fields. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.ScalarJet

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private abbrev cornerInterior : Set OrbitPlane:=univ×ˢIoo 0 (Real.pi/2)

private theorem cornerInterior_open:IsOpen cornerInterior:=isOpen_univ.prod isOpen_Ioo

private abbrev slabCorner (a b:ℝ):Measure OrbitPlane:=
  (slab a b).prod (volume.restrict (Icc 0 (Real.pi/2)))

private theorem slab_continuous_mul {a b:ℝ}{f k:OrbitPlane→ℝ}
    (hf:Integrable f (slabCorner a b))(hk:Continuous k):
    Integrable (fun p=>k p*f p) (slabCorner a b):=by
  obtain ⟨C,hC⟩:=(isCompact_Icc.prod isCompact_Icc :
    IsCompact (rect a b (Real.pi/2))).exists_bound_of_continuousOn hk.continuousOn
  apply (hf.norm.const_mul (max C 0)).mono' (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [cornerSlab_ae_interior a b] with p hp
  change ‖k p*f p‖≤_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC p ⟨Ioc_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).trans (le_max_left _ _)) (norm_nonneg _)

private theorem slab_cutoff_integrable {a b:ℝ}{f:OrbitPlane→ℝ}
    (hf:Integrable f (slabCorner a b))(n:ℕ):
    Integrable (fun p=>cornerAngularCutoff n p.2*f p) (slabCorner a b):=
  slab_continuous_mul hf ((cornerAngularCutoff_smooth n).continuous.comp continuous_snd)

private theorem slab_weighted_cutoff_integrable {a b:ℝ}{f:OrbitPlane→ℝ}
    (hf:Integrable f (slabCorner a b))(n:ℕ):
    Integrable (fun p=>Real.sin (2*p.2)*deriv (cornerAngularCutoff n) p.2*f p) (slabCorner a b):=
  slab_continuous_mul hf (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    ((cornerAngularCutoff_smooth n).continuous_deriv (by simp))).comp continuous_snd)

private theorem coord_product_orbD {u v:ℝ→ℝ}{g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hu:DifferentiableAt ℝ u p.1)(hv:DifferentiableAt ℝ v p.2)
    (hg:DifferentiableAt ℝ g p)(i:Fin 2):
    orbD i (fun z=>u z.1*v z.2*g z) p=
      ((if i=0 then deriv u p.1 else 0)*v p.2+
        u p.1*(if i=1 then deriv v p.2 else 0))*g p+u p.1*v p.2*orbD i g p:=by
  have U:DifferentiableAt ℝ (fun z:OrbitPlane=>u z.1) p:=hu.comp p differentiableAt_fst
  have V:DifferentiableAt ℝ (fun z:OrbitPlane=>v z.2) p:=hv.comp p differentiableAt_snd
  rw [corner_orbD_mul (f:=fun z=>u z.1*v z.2) (U.mul V) hg,
    corner_orbD_mul (f:=fun z=>u z.1) (g:=fun z=>v z.2) U V,orbD_fst hu,orbD_snd hv]

/-- The true compactly supported product test on a time slab has
zero integral of either directional derivative. -/
private theorem slab_flux_zero {a b:ℝ}{η:ℝ→ℝ}(hη:ContDiff ℝ 1 η)
    (hηs:tsupport η⊆Ioo a b)(n:ℕ){g:OrbitPlane→ℝ}
    (hg:ContDiffOn ℝ 1 g cornerInterior)(i:Fin 2):
    Integrable (orbD i (fun p=>η p.1*cornerAngularCutoff n p.2*g p)) (slabCorner a b) ∧
    (∫p,orbD i (fun z=>η z.1*cornerAngularCutoff n z.2*g z) p ∂slabCorner a b)=0:=by
  let χ:=cornerAngularCutoff n
  let φ:=fun p:OrbitPlane=>η p.1*χ p.2
  let F:=fun p:OrbitPlane=>φ p*g p
  have hsub:support φ⊆tsupport η×ˢtsupport χ:=by
    intro p hp
    have hn:η p.1*χ p.2≠0:=hp
    exact ⟨subset_closure (show p.1∈support η from fun hz=>hn (by rw [hz,zero_mul])),
      subset_closure (show p.2∈support χ from fun hz=>hn (by rw [hz,mul_zero]))⟩
  have hcl:tsupport φ⊆tsupport η×ˢtsupport χ:=closure_minimal hsub ((isClosed_tsupport η).prod (isClosed_tsupport χ))
  have hinside:tsupport φ⊆cornerInterior:=fun p hp=>⟨mem_univ _,cornerAngularCutoff_tsupport n (hcl hp).2⟩
  have hrect:tsupport φ⊆rect a b (Real.pi/2):=fun p hp=>⟨Ioo_subset_Icc_self (hηs (hcl hp).1),
    Ioo_subset_Icc_self (cornerAngularCutoff_tsupport n (hcl hp).2)⟩
  have hc:HasCompactSupport φ:=HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) (subset_closure.trans hrect)
  have hφ:ContDiff ℝ 1 φ:=(hη.comp contDiff_fst).mul (((cornerAngularCutoff_smooth n).of_le (by simp)).comp contDiff_snd)
  have hF:ContDiff ℝ 1 F:=compact_local_product cornerInterior_open hφ hinside hg
  have hFs:tsupport F⊆rect a b (Real.pi/2):=tsupport_mul_subset_left.trans hrect
  have htest:IsC1TestOn (rect a b (Real.pi/2)) F:=⟨hF,hc.mul_right,hFs⟩
  have hI:Integrable (orbD i F) volume:=htest.integrable_fderiv (planarBasis i)
  have hzero:(∫p,orbD i F p)=0:=by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact htest.integral_fderiv_eq_zero (μ:=(volume:Measure ℝ).prod volume) (planarBasis i)
  change Integrable (orbD i F) (slabCorner a b)∧_
  rw [show slabCorner a b=volume.restrict (rect a b (Real.pi/2)) from cornerSlab_product_eq_rect a b]
  refine ⟨hI.integrableOn,?_⟩
  change (∫p in rect a b (Real.pi/2),orbD i F p)=0
  rw [←integral_indicator (s:=rect a b (Real.pi/2)) (by exact measurableSet_Icc.prod measurableSet_Icc)]
  convert hzero using 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp:p∈rect a b (Real.pi/2)
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp]
    have h0:F=ᶠ[𝓝 p](fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp (fun hz=>hp (hFs hz))
    rw [corner_orbD_germ h0 i]
    simp [orbD]

private theorem slab_projection_integral (a b:ℝ)(j:ℕ)(f:OrbitPlane→ℝ)(k:ℝ→ℝ)
    (hI:Integrable (fun p:OrbitPlane=>k p.1*(Real.sin (2*p.2)*cornerLegendreProfile j p.2*f p)) (slabCorner a b)):
    (∫p,k p.1*(Real.sin (2*p.2)*cornerLegendreProfile j p.2*f p) ∂slabCorner a b)=
      ∫t,k t*cornerLegendreMode f j t ∂slab a b:=by
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with t
  rw [cornerLegendreMode_eq_integral_Icc,←integral_const_mul]

private theorem slab_cutoff_limit_zero {a b:ℝ}{g e:OrbitPlane→ℝ}
    (hg:Integrable g (slabCorner a b))(he:Integrable e (slabCorner a b))
    (hz:∀n:ℕ,(∫p,cornerAngularCutoff n p.2*g p ∂slabCorner a b)+
      (∫p,Real.sin (2*p.2)*deriv (cornerAngularCutoff n) p.2*e p ∂slabCorner a b)=0):
    (∫p,g p ∂slabCorner a b)=0:=by
  have ha:∀ᵐ p∂slabCorner a b,p.2∈Ioo 0 (Real.pi/2):=
    (cornerSlab_ae_interior a b).mono fun p hp=>hp.2
  have h1:=cornerAngularCutoff_integral_tendsto measurable_snd ha hg
  have h2:=cornerAngularCutoff_weighted_error_tendsto measurable_snd ha he
  have J:=h1.add h2
  rw [add_zero] at J
  exact tendsto_nhds_unique J (tendsto_const_nhds.congr (fun n=> (hz n).symm))

private theorem slab_first_projection (a b:ℝ)(j:ℕ){h:OrbitPlane→ℝ}
    (hs:ContDiffOn ℝ ∞ h cornerInterior)
    (hi:Integrable h (slabCorner a b))(hti:Integrable (orbD 0 h) (slabCorner a b))
    {η:ℝ→ℝ}(hη:ContDiff ℝ 1 η)(hηs:tsupport η⊆Ioo a b):
    -(∫t,deriv η t*cornerLegendreMode h j t ∂slab a b)=
      ∫t,η t*cornerLegendreMode (orbD 0 h) j t ∂slab a b:=by
  let U:=cornerInterior
  let W:=fun y:ℝ=>Real.sin (2*y)*cornerLegendreProfile j y
  have Wc:ContDiff ℝ ∞ W:=(Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul (cornerLegendreProfile_smooth j)
  let g:=fun p:OrbitPlane=>W p.2*h p
  have gs:ContDiffOn ℝ ∞ g U:=(Wc.comp contDiff_snd).contDiffOn.mul hs
  let A:=fun p:OrbitPlane=>deriv η p.1*(W p.2*h p)
  let B:=fun p:OrbitPlane=>η p.1*(W p.2*orbD 0 h p)
  have Ai:Integrable A (slabCorner a b):=by
    have J:=slab_continuous_mul hi (((hη.continuous_deriv (by simp)).comp continuous_fst).mul (Wc.continuous.comp continuous_snd))
    exact J.congr (ae_of_all _ fun p=>by unfold A;simp only [Pi.mul_apply,Function.comp_apply];ring)
  have Bi:Integrable B (slabCorner a b):=by
    have J:=slab_continuous_mul hti ((hη.continuous.comp continuous_fst).mul (Wc.continuous.comp continuous_snd))
    exact J.congr (ae_of_all _ fun p=>by unfold B;simp only [Pi.mul_apply,Function.comp_apply];ring)
  have Z(n:ℕ):(∫p,cornerAngularCutoff n p.2*(A p+B p) ∂slabCorner a b)=0:=by
    obtain ⟨_,hzero⟩:=slab_flux_zero hη hηs n (gs.of_le (by simp)) 0
    rw [←hzero]
    apply integral_congr_ae
    filter_upwards [cornerSlab_ae_interior a b] with p hp
    have hpU:p∈U:=⟨mem_univ _,hp.2⟩
    have hd: DifferentiableAt ℝ h p:=(hs.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
    have gd:DifferentiableAt ℝ g p:=(gs.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
    have D:orbD 0 g p=W p.2*orbD 0 h p:=by
      unfold g
      rw [corner_orbD_mul (f:=fun z=>W z.2) ((Wc.comp contDiff_snd).differentiable (by simp) p) hd,orbD_snd (Wc.differentiable (by simp) p.2)]
      norm_num
    rw [coord_product_orbD (hη.differentiable (by simp) p.1) ((cornerAngularCutoff_smooth n).differentiable (by simp) p.2) gd,D]
    unfold A B g
    norm_num
    ring
  have htest:=slab_cutoff_limit_zero (Ai.add Bi) (integrable_zero _ _ (μ:=slabCorner a b)) (fun n=>by
    simpa only [Pi.add_apply,Pi.zero_apply,mul_zero,integral_zero,add_zero] using Z n)
  have hsum:(∫p,A p+B p ∂slabCorner a b)=0:=htest
  rw [show (∫p,A p+B p ∂slabCorner a b)=(∫p,A p ∂slabCorner a b)+(∫p,B p ∂slabCorner a b) from integral_add Ai Bi] at hsum
  have HA:=slab_projection_integral a b j h (deriv η) Ai
  have HB:=slab_projection_integral a b j (orbD 0 h) η Bi
  change (∫p,A p ∂slabCorner a b)=_ at HA
  change (∫p,B p ∂slabCorner a b)=_ at HB
  rw [HA,HB] at hsum
  linarith only [hsum]

private theorem slab_second_projection (a b:ℝ)(j:ℕ)(hj:0<j){h:OrbitPlane→ℝ}
    (hs:ContDiffOn ℝ ∞ h cornerInterior)
    (hi:Integrable h (slabCorner a b))(hti:Integrable (orbD 0 h) (slabCorner a b))
    (hθi:Integrable (orbD 1 h) (slabCorner a b))
    {H:ℝ→ℝ}(hH:ContDiff ℝ ∞ H)(hpos:∀t,0<H t)
    (hEq:∀t θ,θ∈Ioo 0 (Real.pi/2)→
      Real.sin (2*θ)*(orbD 0 (orbD 0 h) (t,θ)+(deriv H t/H t)*orbD 0 h (t,θ))+
        orbD 1 (fun p=>Real.sin (2*p.2)*orbD 1 h p) (t,θ)=2*Real.sin (2*θ))
    {η:ℝ→ℝ}(hη:ContDiff ℝ 1 η)(hηs:tsupport η⊆Ioo a b):
    -(∫t,deriv η t*(H t*cornerLegendreMode (orbD 0 h) j t) ∂slab a b)=
      ∫t,η t*((4*(j:ℝ)*((j:ℝ)+1))*H t*cornerLegendreMode h j t) ∂slab a b:=by
  let U:=cornerInterior
  let lam:=4*(j:ℝ)*((j:ℝ)+1)
  let w:=fun y:ℝ=>Real.sin (2*y)
  let P:=cornerLegendreProfile j
  let W:=fun y=>w y*P y
  let V:=fun y=>w y*deriv P y
  have ws:ContDiff ℝ ∞ w:=Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have Ps:ContDiff ℝ ∞ P:=cornerLegendreProfile_smooth j
  have Pds:ContDiff ℝ ∞ (deriv P):=(contDiff_infty_iff_deriv.mp Ps).2
  have Ws:ContDiff ℝ ∞ W:=ws.mul Ps
  have Vs:ContDiff ℝ ∞ V:=ws.mul Pds
  let ht:=orbD 0 h
  let hθ:=orbD 1 h
  let F:=fun p:OrbitPlane=>w p.2*hθ p
  have hts:ContDiffOn ℝ ∞ ht U:=orbD_locally_smooth cornerInterior_open hs 0
  have hθs:ContDiffOn ℝ ∞ hθ U:=orbD_locally_smooth cornerInterior_open hs 1
  have Fs:ContDiffOn ℝ ∞ F U:=(ws.comp contDiff_snd).contDiffOn.mul hθs
  let g0:=fun p:OrbitPlane=>H p.1*W p.2*ht p
  let g1:=fun p:OrbitPlane=>H p.1*P p.2*F p
  let g2:=fun p:OrbitPlane=>H p.1*V p.2*h p
  have gs0:ContDiffOn ℝ ∞ g0 U:=((hH.comp contDiff_fst).mul (Ws.comp contDiff_snd)).contDiffOn.mul hts
  have gs1:ContDiffOn ℝ ∞ g1 U:=((hH.comp contDiff_fst).mul (Ps.comp contDiff_snd)).contDiffOn.mul Fs
  have gs2:ContDiffOn ℝ ∞ g2 U:=((hH.comp contDiff_fst).mul (Vs.comp contDiff_snd)).contDiffOn.mul hs
  let A:=fun p:OrbitPlane=>(deriv η p.1*H p.1)*(W p.2*ht p)
  let B:=fun p:OrbitPlane=>(η p.1*lam*H p.1)*(W p.2*h p)
  let D:=fun p:OrbitPlane=>(2*η p.1*H p.1)*(W p.2*(1:ℝ))
  let E:=fun p:OrbitPlane=>η p.1*H p.1*(P p.2*hθ p-deriv P p.2*h p)
  have Ai:Integrable A (slabCorner a b):=by
    have J:=slab_continuous_mul hti ((((hη.continuous_deriv (by simp)).comp continuous_fst).mul
      (hH.continuous.comp continuous_fst)).mul (Ws.continuous.comp continuous_snd))
    exact J.congr (ae_of_all _ fun p=>by unfold A;simp only [Pi.mul_apply,Function.comp_apply];ring)
  have Bi:Integrable B (slabCorner a b):=by
    have J:=slab_continuous_mul hi ((((hη.continuous.comp continuous_fst).mul (continuous_const : Continuous (fun _ : OrbitPlane=>lam))).mul
      (hH.continuous.comp continuous_fst)).mul (Ws.continuous.comp continuous_snd))
    exact J.congr (ae_of_all _ fun p=>by unfold B;simp only [Pi.mul_apply,Function.comp_apply];ring)
  have Di:Integrable D (slabCorner a b):=by
    let:IsFiniteMeasure (slab a b):=isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    let:IsFiniteMeasure (volume.restrict (Icc 0 (Real.pi/2))):=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have I:Integrable (fun _:OrbitPlane=>(1:ℝ)) (slabCorner a b):=integrable_const _
    have J:=slab_continuous_mul I ((((continuous_const : Continuous (fun _ : OrbitPlane=>(2:ℝ))).mul (hη.continuous.comp continuous_fst)).mul
      (hH.continuous.comp continuous_fst)).mul (Ws.continuous.comp continuous_snd))
    exact J.congr (ae_of_all _ fun p=>by unfold D;simp only [Pi.mul_apply,Function.comp_apply];ring)
  have Ei:Integrable E (slabCorner a b):=by
    have J:=slab_continuous_mul hθi (((hη.continuous.comp continuous_fst).mul
      (hH.continuous.comp continuous_fst)).mul (Ps.continuous.comp continuous_snd))
    have K:=slab_continuous_mul hi (((hη.continuous.comp continuous_fst).mul
      (hH.continuous.comp continuous_fst)).mul (Pds.continuous.comp continuous_snd))
    exact (J.sub K).congr (ae_of_all _ fun p=>by unfold E;simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply];ring)
  have Gi:Integrable (fun p=>A p+B p+D p) (slabCorner a b):=(Ai.add Bi).add Di
  have zeros(n:ℕ):(∫p,cornerAngularCutoff n p.2*(A p+B p+D p) ∂slabCorner a b)+
      (∫p,w p.2*deriv (cornerAngularCutoff n) p.2*E p ∂slabCorner a b)=0:=by
    let χ:=cornerAngularCutoff n
    let F0:=fun p:OrbitPlane=>η p.1*χ p.2*g0 p
    let F1:=fun p:OrbitPlane=>η p.1*χ p.2*g1 p
    let F2:=fun p:OrbitPlane=>η p.1*χ p.2*g2 p
    obtain ⟨F0i,F0z⟩:=slab_flux_zero hη hηs n (gs0.of_le (by simp)) 0
    obtain ⟨F1i,F1z⟩:=slab_flux_zero hη hηs n (gs1.of_le (by simp)) 1
    obtain ⟨F2i,F2z⟩:=slab_flux_zero hη hηs n (gs2.of_le (by simp)) 1
    have i0:Integrable (orbD 0 F0) (slabCorner a b):=F0i
    have i1:Integrable (orbD 1 F1) (slabCorner a b):=F1i
    have i2:Integrable (orbD 1 F2) (slabCorner a b):=F2i
    have z0:(∫p,orbD 0 F0 p ∂slabCorner a b)=0:=F0z
    have z1:(∫p,orbD 1 F1 p ∂slabCorner a b)=0:=F1z
    have z2:(∫p,orbD 1 F2 p ∂slabCorner a b)=0:=F2z
    have hpoint:∀ᵐ p∂slabCorner a b,
        χ p.2*(A p+B p+D p)+w p.2*deriv χ p.2*E p=
          orbD 0 F0 p+orbD 1 F1 p-orbD 1 F2 p:=by
      filter_upwards [cornerSlab_ae_interior a b] with p hp
      have hpU:p∈U:=⟨mem_univ _,hp.2⟩
      have hg0: DifferentiableAt ℝ g0 p:=(gs0.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
      have hg1: DifferentiableAt ℝ g1 p:=(gs1.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
      have hg2: DifferentiableAt ℝ g2 p:=(gs2.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
      have hhd: DifferentiableAt ℝ h p:=(hs.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
      have htd: DifferentiableAt ℝ ht p:=(hts.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
      have hFd: DifferentiableAt ℝ F p:=(Fs.contDiffAt (cornerInterior_open.mem_nhds hpU)).differentiableAt (by simp)
      have d0:orbD 0 g0 p=deriv H p.1*W p.2*ht p+H p.1*W p.2*orbD 0 ht p:=by
        unfold g0
        rw [coord_product_orbD (hH.differentiable (by simp) p.1) (Ws.differentiable (by simp) p.2) htd]
        norm_num
      have d1:orbD 1 g1 p=H p.1*deriv P p.2*F p+H p.1*P p.2*orbD 1 F p:=by
        unfold g1
        rw [coord_product_orbD (hH.differentiable (by simp) p.1) (Ps.differentiable (by simp) p.2) hFd]
        norm_num
      have d2:orbD 1 g2 p=H p.1*deriv V p.2*h p+H p.1*V p.2*hθ p:=by
        unfold g2
        rw [coord_product_orbD (hH.differentiable (by simp) p.1) (Vs.differentiable (by simp) p.2) hhd]
        unfold hθ
        norm_num
      have dV:deriv V p.2= -lam*W p.2:=by
        unfold V lam W w P
        rw [cornerLegendreProfile_weighted_equation]
        ring
      have PDE:w p.2*(orbD 0 ht p+(deriv H p.1/H p.1)*ht p)+orbD 1 F p=2*w p.2:=hEq p.1 p.2 hp.2
      have Q: H p.1*(w p.2*orbD 0 ht p+orbD 1 F p)+deriv H p.1*w p.2*ht p=2*H p.1*w p.2:=by
        calc
          _ = H p.1*(w p.2*(orbD 0 ht p+(deriv H p.1/H p.1)*ht p)+orbD 1 F p):=by
            field_simp [(hpos p.1).ne']
            ring
          _ = _ :=by rw [PDE];ring
      let hηd:=hη.differentiable (by simp) p.1
      let hχd: DifferentiableAt ℝ χ p.2:=(cornerAngularCutoff_smooth n).differentiable (by simp) p.2
      unfold F0 F1 F2
      rw [coord_product_orbD hηd hχd hg0,coord_product_orbD hηd hχd hg1,coord_product_orbD hηd hχd hg2,d0,d1,d2,dV]
      norm_num
      unfold A B D E g0 g1 g2 W V F
      linear_combination -η p.1*χ p.2*P p.2*Q
    have C1:Integrable (fun p=>χ p.2*(A p+B p+D p)) (slabCorner a b):=slab_cutoff_integrable Gi n
    have C2:Integrable (fun p=>w p.2*deriv χ p.2*E p) (slabCorner a b):=slab_weighted_cutoff_integrable Ei n
    change (∫p,χ p.2*(A p+B p+D p) ∂slabCorner a b)+(∫p,w p.2*deriv χ p.2*E p ∂slabCorner a b)=0
    rw [←show (∫p,χ p.2*(A p+B p+D p)+w p.2*deriv χ p.2*E p ∂slabCorner a b)=_ from integral_add C1 C2,
      integral_congr_ae hpoint]
    have S:(∫p,orbD 0 F0 p+orbD 1 F1 p-orbD 1 F2 p ∂slabCorner a b)=
        (∫p,orbD 0 F0 p ∂slabCorner a b)+(∫p,orbD 1 F1 p ∂slabCorner a b)-(∫p,orbD 1 F2 p ∂slabCorner a b):=by
      simpa only [Pi.add_apply,integral_add i0 i1] using (integral_sub (i0.add i1) i2)
    rw [S,z0,z1,z2]
    ring
  have hsum:(∫p,A p+B p+D p ∂slabCorner a b)=0:=slab_cutoff_limit_zero Gi Ei zeros
  have S:(∫p,A p+B p+D p ∂slabCorner a b)=
      (∫p,A p ∂slabCorner a b)+(∫p,B p ∂slabCorner a b)+(∫p,D p ∂slabCorner a b):=by
    simpa only [Pi.add_apply,integral_add Ai Bi] using (integral_add (Ai.add Bi) Di)
  have HA:=slab_projection_integral a b j ht (fun t=>deriv η t*H t) Ai
  have HB:=slab_projection_integral a b j h (fun t=>η t*lam*H t) Bi
  have HD:=slab_projection_integral a b j (fun _=>1) (fun t=>2*η t*H t) Di
  change (∫p,A p ∂slabCorner a b)=_ at HA
  change (∫p,B p ∂slabCorner a b)=_ at HB
  change (∫p,D p ∂slabCorner a b)=_ at HD
  have Hzero:∀t:ℝ,cornerLegendreMode (fun _=>1) j t=0:=by
    intro t
    rw [cornerLegendreMode_eq_integral_Icc]
    simp only [mul_one]
    exact cornerLegendre_profile_weighted_mean_Icc_zero j hj
  simp only [Hzero,mul_zero,integral_zero] at HD
  rw [S,HA,HB,HD,add_zero] at hsum
  have hA:(∫t,deriv η t*H t*cornerLegendreMode ht j t ∂slab a b)=
      ∫t,deriv η t*(H t*cornerLegendreMode ht j t) ∂slab a b:=by
    apply integral_congr_ae
    filter_upwards with t
    ring
  have hB:(∫t,η t*lam*H t*cornerLegendreMode h j t ∂slab a b)=
      ∫t,η t*(lam*H t*cornerLegendreMode h j t) ∂slab a b:=by
    apply integral_congr_ae
    filter_upwards with t
    ring
  rw [hA,hB] at hsum
  change -(∫t,deriv η t*(H t*cornerLegendreMode ht j t) ∂slab a b)=∫t,η t*(lam*H t*cornerLegendreMode h j t) ∂slab a b
  linarith only [hsum]

/-- True weak projection of the finite-energy weighted equation.
Smoothness is only on the open angular strip. The projected scalar
and its first time derivative satisfy both compact-test balances on
each finite time slab; no angular trace derivative is postulated. -/
theorem cornerLegendreMode_weak_projection (j:ℕ)(hj:0<j)
    (H:ℝ→ℝ)(h:OrbitPlane→ℝ)(hH:ContDiff ℝ ∞ H)(hpos:∀t,0<H t)
    (hs:ContDiffOn ℝ ∞ h (univ×ˢIoo 0 (Real.pi/2)))
    (h2:∀a b:ℝ,a<b→IntegrableOn (fun p=>h p^2) (rect a b (Real.pi/2)))
    (ht2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 0 h p^2) (rect a b (Real.pi/2)))
    (hθ2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 1 h p^2) (rect a b (Real.pi/2)))
    (hEq:∀t θ,θ∈Ioo 0 (Real.pi/2)→
      Real.sin (2*θ)*(orbD 0 (orbD 0 h) (t,θ)+(deriv H t/H t)*orbD 0 h (t,θ))+
        orbD 1 (fun p=>Real.sin (2*p.2)*orbD 1 h p) (t,θ)=2*Real.sin (2*θ)):
    ∀a b:ℝ,a<b→
      Integrable (cornerLegendreMode h j) (slab a b) ∧
      Integrable (cornerLegendreMode (orbD 0 h) j) (slab a b) ∧
      ∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo a b→
        -(∫t,deriv η t*cornerLegendreMode h j t ∂slab a b)=
          (∫t,η t*cornerLegendreMode (orbD 0 h) j t ∂slab a b) ∧
        -(∫t,deriv η t*(H t*cornerLegendreMode (orbD 0 h) j t) ∂slab a b)=
          ∫t,η t*((4*(j:ℝ)*((j:ℝ)+1))*H t*cornerLegendreMode h j t) ∂slab a b:=by
  intro a b hab
  have hi:=cornerSlab_integrable_of_square a b hs.continuousOn (h2 a b hab)
  have ht:=cornerSlab_integrable_of_square a b (orbD_locally_smooth cornerInterior_open hs 0).continuousOn (ht2 a b hab)
  have hθ:=cornerSlab_integrable_of_square a b (orbD_locally_smooth cornerInterior_open hs 1).continuousOn (hθ2 a b hab)
  obtain ⟨hI,hG⟩:=cornerLegendreMode_local_integrability j h hs h2 ht2 a b hab
  exact ⟨hI,hG,fun η hη hηs=>⟨slab_first_projection a b j hs hi ht hη hηs,
    slab_second_projection a b j hj hs hi ht hθ hH hpos hEq hη hηs⟩⟩

/-- The true angular derivative has an integrable section for almost
every time, by finite-slab Fubini followed by countable exhaustion. -/
theorem cornerAngularDerivative_intervalIntegrable_ae (h:OrbitPlane→ℝ)
    (hs:ContDiffOn ℝ ∞ h (univ×ˢIoo 0 (Real.pi/2)))
    (hθ2:∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 1 h p^2) (rect a b (Real.pi/2))):
    ∀ᵐ t:ℝ∂volume,IntervalIntegrable (fun θ=>orbD 1 h (t,θ)) volume 0 (Real.pi/2):=by
  let ν:Measure ℝ:=volume.restrict (Icc 0 (Real.pi/2))
  have hc:ContinuousOn (orbD 1 h) cornerInterior:=(orbD_locally_smooth cornerInterior_open hs 1).continuousOn
  have A(n:ℕ):∀ᵐ t:ℝ∂volume,t∈Ioc (-(n:ℝ)-1) ((n:ℝ)+1)→
      Integrable (fun θ=>orbD 1 h (t,θ)) ν:=by
    have hab:-(n:ℝ)-1<(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hi:=cornerSlab_integrable_of_square (-(n:ℝ)-1) ((n:ℝ)+1) hc (hθ2 _ _ hab)
    have H:∀ᵐ t∂slab (-(n:ℝ)-1) ((n:ℝ)+1),Integrable (fun θ=>orbD 1 h (t,θ)) ν:=hi.prod_right_ae
    exact (ae_restrict_iff' measurableSet_Ioc).mp H
  filter_upwards [ae_all_iff.mpr A] with t ht
  obtain ⟨n,hn⟩:=exists_nat_gt |t|
  have htmem:t∈Ioc (-(n:ℝ)-1) ((n:ℝ)+1):=⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity : (0:ℝ)≤Real.pi/2)).2 (ht n htmem)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
