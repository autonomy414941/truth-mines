/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisExtendedMass
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPatchBounds
import Mathlib.Tactic

/-! # Actual reflected extended open-axis patch bounds

The one-sided physical mass bound is transported by the genuine affine
chart and Euclidean packing. The even reflection doubles the mass;
the square-completed defect is the actual native potential defect,
including the regular central edge by continuity. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem axis_packed_reflect (p : OrbitPlane) :
    microscopicEuclidean (cornerThetaReflect 0 p)=
      polarAffine 0 0 true (microscopicEuclidean p) := by
  have h := polarAffine_coords 0 0 true (microscopicEuclidean p)
  have h0 := congrArg Prod.fst (microscopicEuclidean_plane p)
  have h1 := congrArg Prod.snd (microscopicEuclidean_plane p)
  ext i
  fin_cases i
  · change p.1=(polarAffine 0 0 true (microscopicEuclidean p)) 0
    rw [h.1,zero_add]
    exact h0.symm
  · change 2*0-p.2=(polarAffine 0 0 true (microscopicEuclidean p)) 1
    rw [h.2]
    change 2*0-p.2=0-((microscopicEuclidean p) 1)
    change (microscopicEuclidean p) 1=p.2 at h1
    rw [h1]
    ring

private theorem raw_axis_even {f : E₂→ℝ} (he : f∘polarAffine 0 0 true=f) :
    (f∘microscopicEuclidean)∘cornerThetaReflect 0=f∘microscopicEuclidean := by
  funext p
  change f (microscopicEuclidean (cornerThetaReflect 0 p))=f (microscopicEuclidean p)
  rw [axis_packed_reflect]
  exact congrFun he _

private theorem raw_axis_domain (S : Space) (c δ : ℝ) {p : OrbitPlane}
    (hx : 0<c+p.1) (hx' : c+p.1<S.μ*Real.pi) (hy : |p.2|<δ) :
    microscopicEuclidean p∈nativeOpenAxisChartDomain S c δ := by
  have h0 := congrArg Prod.fst (microscopicEuclidean_plane p)
  have h1 := congrArg Prod.snd (microscopicEuclidean_plane p)
  change (microscopicEuclidean p) 0=p.1 at h0
  change (microscopicEuclidean p) 1=p.2 at h1
  change 0<c+(microscopicEuclidean p) 0 ∧ c+(microscopicEuclidean p) 0<S.μ*Real.pi ∧
    |(microscopicEuclidean p) 1|<δ
  rw [h0,h1]
  exact ⟨hx,hx',hy⟩

private theorem raw_axis_W_smooth (S : Space) (T : GlobalTwist S) (north : Bool) (c B : ℝ)
    {p : OrbitPlane} (hx : 0<c+p.1) (hx' : c+p.1<S.μ*Real.pi) (hy : |p.2|<Real.pi) :
    ContDiffAt ℝ ∞ (nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean) p :=
  (nativeOpenAxisReflectedW_smoothAt S T north c B (raw_axis_domain S c Real.pi hx hx' hy)).comp p
    microscopicEuclidean_smooth.contDiffAt

private theorem raw_axis_laplacian (S : Space) (T : GlobalTwist S) (north : Bool) (c B : ℝ)
    {p : OrbitPlane} (hx : 0<c+p.1) (hx' : c+p.1<S.μ*Real.pi) (hy : |p.2|<Real.pi) :
    conformalLaplacian 1 (nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean) p =
      Δ (nativeOpenAxisReflectedW S T north c B) (microscopicEuclidean p) := by
  let W := nativeOpenAxisReflectedW S T north c B
  have h := raw_axis_W_smooth S T north c B hx hx' hy
  have hs : ContDiffAt ℝ ∞ (W∘microscopicEuclidean) (euclideanPlane (microscopicEuclidean p)) := by
    rwa [microscopicEuclidean_plane]
  have H := cornerPacked_laplacian hs
  rw [microscopicEuclidean_plane] at H
  have he : (W∘microscopicEuclidean)∘euclideanPlane=W :=
    funext fun z=>congrArg W (microscopicEuclidean_leftInv z)
  rw [he] at H
  exact H.symm

private theorem raw_axis_gradient (S : Space) (north : Bool) (c : ℝ) (p : OrbitPlane) :
    Real.sqrt (conformalDot 1 (nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean)
      (nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean) p)=
      ‖fderiv ℝ (nativeOpenAxisReflectedSigma S north c) (microscopicEuclidean p)‖ := by
  let s := nativeOpenAxisReflectedSigma S north c
  have h : ContDiff ℝ ∞ (s∘microscopicEuclidean) :=
    (nativeOpenAxisReflectedSigma_smooth S north c).comp microscopicEuclidean_smooth
  have H := cornerPacked_gradient_norm (h.differentiable (by simp) (euclideanPlane (microscopicEuclidean p)))
  have he : (s∘microscopicEuclidean)∘euclideanPlane=s :=
    funext fun z=>congrArg s (microscopicEuclidean_leftInv z)
  rw [he,microscopicEuclidean_plane] at H
  exact H.symm

private theorem axis_raw_defect_positive (S : Space) (T : GlobalTwist S) (north : Bool) (c : ℝ)
    {δ B : ℝ} (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀p∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north p|≤B)
    {p : OrbitPlane} (hx : 0<c+p.1) (hx' : c+p.1<S.μ*Real.pi)
    (hy : 0<p.2) (hy' : p.2<δ) :
    let f := nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean
    let sigma := nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean
    conformalDot 1 (fun q=>f q-sigma q) (fun q=>f q-sigma q) p≤
      axisDefectConstant B*(-conformalLaplacian 1 f p) := by
  let z := microscopicEuclidean p
  let q := nativeOpenAxisChart S north c z
  let W := nativeOpenAxisReflectedW S T north c B
  let s := nativeOpenAxisReflectedSigma S north c
  let f := W∘microscopicEuclidean
  let sigma := s∘microscopicEuclidean
  let D := fun p=>f p-sigma p
  let Dp := nativeAxisPotentialDefect S T north B
  have hp : q=((c+p.1)/S.μ,if north then p.2 else Real.pi-p.2) := by
    have H := nativeOpenAxisChart_coords S north c z
    have h0 := congrArg Prod.fst (microscopicEuclidean_plane p)
    have h1 := congrArg Prod.snd (microscopicEuclidean_plane p)
    change z 0=p.1 at h0
    change z 1=p.2 at h1
    rwa [h0,h1] at H
  have hqX : q.1∈Ioo (0:ℝ) Real.pi := by
    rw [hp]
    exact ⟨div_pos hx S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hx'])⟩
  have hqY : q.2∈Ioo (0:ℝ) Real.pi := by
    rw [hp]
    cases north <;> simp <;> constructor <;> linarith
  have hq : q∈Exterior := ⟨hqX,hqY⟩
  have hcollar : q∈relativeAxisCollar north δ := by
    refine ⟨Ioo_subset_Icc_self hqX,?_⟩
    rw [hp]
    cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] <;> constructor <;> linarith
  have hw : q∈nativeOpenAxisWindow S north δ (c+p.1) (c+p.1) := by
    refine ⟨?_,hcollar.2⟩
    rw [hp]
    exact ⟨le_rfl,le_rfl⟩
  have hδ : 0<δ := hy.trans hy'
  have hf0 : ContDiffAt ℝ ∞ Dp q :=
    (nativeOpenAxisSquarePotential_smoothAt S T north hx hx' hδ hδπ hw).sub S.a_smooth.contDiffAt
  have hphys := nativeAxisPotentialDefect_bound S T north hB hq (htwist q hcollar)
  have hz : z∈nativeOpenAxisChartDomain S c Real.pi :=
    raw_axis_domain S c Real.pi hx hx' (by rw [abs_of_pos hy];exact hy'.trans hδπ)
  have hF : ContDiffAt ℝ ∞ D p :=
    (raw_axis_W_smooth S T north c B hx hx' (by rw [abs_of_pos hy];exact hy'.trans hδπ)).sub
      ((nativeOpenAxisReflectedSigma_smooth S north c).comp microscopicEuclidean_smooth).contDiffAt
  have hpack : D∘euclideanPlane=(fun z=>W z-s z) :=
    funext fun v=>congrArg₂ (fun x y:ℝ=>x-y) (congrArg W (microscopicEuclidean_leftInv v))
      (congrArg s (microscopicEuclidean_leftInv v))
  have hDpack := cornerPacked_gradient_norm (z:=z)
    ((show ContDiffAt ℝ ∞ D (euclideanPlane z) by rw [show euclideanPlane z=p from microscopicEuclidean_plane p];exact hF).differentiableAt (by simp))
  rw [hpack,show euclideanPlane z=p from microscopicEuclidean_plane p] at hDpack
  have hnonneg : 0≤conformalDot 1 D D p := by
    rw [dot_eq_dsum]
    simp only [←pow_two]
    positivity
  have hN : gradSq (fun z=>W z-s z) z=conformalDot 1 D D p := by
    rw [←LocalDisk.gradientMagnitude_sq_eq_gradSq]
    change ‖fderiv ℝ (fun z=>W z-s z) z‖^2=_
    rw [hDpack,Real.sq_sqrt hnonneg]
  have hP : gradSq (fun z=>W z-s z) z=conformalDot S.μ Dp Dp q := by
    have hfd : DifferentiableAt ℝ Dp (physicalTargetPoint S (nativeOpenAxisAffine north c z)) := hf0.differentiableAt (by simp)
    have hpd : DifferentiableAt ℝ (physicalTargetScalar S Dp) (nativeOpenAxisAffine north c z) :=
      hfd.comp (nativeOpenAxisAffine north c z) ((physicalTargetPoint_smooth S).differentiable (by simp) _)
    change gradSq (physicalTargetScalar S Dp∘nativeOpenAxisAffine north c) z=_
    have hA := polarAffine_gradSq c (if north then 0 else Real.pi) (!north) (z:=z) hpd
    change gradSq (physicalTargetScalar S Dp∘nativeOpenAxisAffine north c) z=
      gradSq (physicalTargetScalar S Dp) (nativeOpenAxisAffine north c z) at hA
    rw [hA,dot_eq_dsum]
    simp only [gradSq,physicalTargetScalar_partial S hfd,pow_two]
    rfl
  change conformalDot 1 D D p≤axisDefectConstant B*(-conformalLaplacian 1 f p)
  rw [←hN,hP,raw_axis_laplacian S T north c B hx hx' (by rw [abs_of_pos hy];exact hy'.trans hδπ)]
  rw [nativeOpenAxisReflected_W_laplacian S T north c B hz]
  exact hphys

private theorem raw_axis_orbD_smooth {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f p)(i:Fin 2) : ContDiffAt ℝ ∞ (orbD i f) p :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem raw_axis_defect_edge {f s : OrbitPlane→ℝ} {C t δ : ℝ}
    (hδ : 0<δ) (hf : ContDiffAt ℝ ∞ f (t,0)) (hs : ContDiffAt ℝ ∞ s (t,0))
    (h : ∀y∈Ioo 0 δ,conformalDot 1 (fun p=>f p-s p) (fun p=>f p-s p) (t,y)≤
      C*(-conformalLaplacian 1 f (t,y))) :
    conformalDot 1 (fun p=>f p-s p) (fun p=>f p-s p) (t,0)≤C*(-conformalLaplacian 1 f (t,0)) := by
  let D := fun p=>f p-s p
  have hD : ContDiffAt ℝ ∞ D (t,0) := hf.sub hs
  have h0 := (raw_axis_orbD_smooth hD 0).continuousAt
  have h1 := (raw_axis_orbD_smooth hD 1).continuousAt
  have hF : ContinuousAt (fun p=>conformalDot 1 D D p) (t,0) :=
    (continuousAt_const.mul (h0.mul h0)).add (h1.mul h1)
  have hH : ContinuousAt (conformalLaplacian 1 f) (t,0) :=
    (continuousAt_const.mul (raw_axis_orbD_smooth (raw_axis_orbD_smooth hf 0) 0).continuousAt).add
      (raw_axis_orbD_smooth (raw_axis_orbD_smooth hf 1) 1).continuousAt
  have hcl : (0:ℝ)∈closure (Ioo 0 δ) := by
    rw [closure_Ioo (ne_of_lt hδ)]
    exact ⟨le_rfl,hδ.le⟩
  let : NeBot (𝓝[Ioo 0 δ] (0:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact le_of_tendsto_of_tendsto
    (hF.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    ((continuousAt_const.mul hH.neg).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    (eventually_mem_nhdsWithin.mono h)

/-- The actual raw defect bound throughout the signed axis chart. -/
theorem nativeOpenAxis_raw_reflected_defect (S : Space) (T : GlobalTwist S) (north : Bool) (c : ℝ)
    {δ B : ℝ} (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀p∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north p|≤B)
    {p : OrbitPlane} (hx : 0<c+p.1) (hx' : c+p.1<S.μ*Real.pi) (hy : |p.2|<δ) :
    let f := nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean
    let sigma := nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean
    conformalDot 1 (fun q=>f q-sigma q) (fun q=>f q-sigma q) p≤
      axisDefectConstant B*(-conformalLaplacian 1 f p) := by
  let f := nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean
  let sigma := nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean
  let D := fun q=>f q-sigma q
  have hs : ContDiff ℝ ∞ sigma :=
    (nativeOpenAxisReflectedSigma_smooth S north c).comp microscopicEuclidean_smooth
  have heW : f∘cornerThetaReflect 0=f := raw_axis_even (nativeOpenAxisReflectedW_even S T north c B)
  have heS : sigma∘cornerThetaReflect 0=sigma := raw_axis_even (nativeOpenAxisReflectedSigma_even S north c)
  have heD : D∘cornerThetaReflect 0=D := funext fun z=>congrArg₂ (fun x y:ℝ=>x-y)
    (congrFun heW z) (congrFun heS z)
  by_cases hpos : 0<p.2
  · exact axis_raw_defect_positive S T north c hδπ hB htwist hx hx' hpos ((le_abs_self _).trans_lt hy)
  by_cases hneg : p.2<0
  · let z := cornerThetaReflect 0 p
    have hz1 : z.1=p.1 := rfl
    have hz2 : z.2= -p.2 := by change 2*0-p.2= -p.2;ring
    have hxp : 0<c+z.1 := by rwa [hz1]
    have hxp' : c+z.1<S.μ*Real.pi := by rwa [hz1]
    have hyp : 0<z.2 := by rw [hz2];linarith
    have hyp' : z.2<δ := by rw [hz2];exact (neg_le_abs _).trans_lt hy
    have H := axis_raw_defect_positive S T north c hδπ hB htwist hxp hxp' hyp hyp'
    have hf := raw_axis_W_smooth S T north c B hxp hxp' (by rw [abs_of_pos hyp];exact hyp'.trans hδπ)
    have hdot := cornerThetaReflect_dot 0 ((hf.sub hs.contDiffAt).differentiableAt (by simp))
    have hlap := cornerThetaReflect_laplacian 0 hf
    rw [heD] at hdot
    rw [heW] at hlap
    change conformalDot 1 D D p≤axisDefectConstant B*(-conformalLaplacian 1 f p)
    rw [hdot,hlap]
    exact H
  have hp0 : p.2=0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
  have hp : p=(p.1,0) := Prod.ext rfl hp0
  rw [hp]
  apply raw_axis_defect_edge hδ (raw_axis_W_smooth S T north c B hx hx' (by simpa using Real.pi_pos))
    hs.contDiffAt
  intro y hy
  exact axis_raw_defect_positive S T north c hδπ hB htwist hx hx' hy.1 hy.2

/-- Actual fixed-axis reflected patch, with the extended narrow physical
mass bound and no additional family or compactness premise. -/
theorem nativeOpenAxis_extended_reflected_patch_bounds (S : Space) (T : GlobalTwist S)
    (north : Bool) {r0 δ B d c a b L : ℝ} (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2)
    (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (hd : 0<d) (hLower : r0/8≤d) (hUpper : d≤r0/4)
    (hb : ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    (ha : r0/8≤a) (hab : a≤b) (hbnd : b≤S.μ*Real.pi-r0/8) (hL : b-a≤L) :
    let M := nativePolarNormalization S T r0 δ B d
    let C : ℝ := (⌈Real.log 8⌉₊:ℝ)+1
    let K : ℝ := 2*max C (r0*(C+(volume:Measure E₂).real logCornerInnerAxisRect))+((⌈L⌉₊:ℝ)+1)
    let U := Icc (a-c) (b-c) ×ˢ Icc (-(r0/16)) (r0/16)
    let f := nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean
    let sigma := nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean
    ReflectedCornerPatchBounds M (2*K) (axisDefectConstant B) U f sigma := by
  let M := nativePolarNormalization S T r0 δ B d
  let C : ℝ := (⌈Real.log 8⌉₊:ℝ)+1
  let K : ℝ := 2*max C (r0*(C+(volume:Measure E₂).real logCornerInnerAxisRect))+((⌈L⌉₊:ℝ)+1)
  let u := r0/16
  let U := Icc (a-c) (b-c) ×ˢ Icc (-u) u
  let V := Icc (a-c) (b-c) ×ˢ Icc 0 u
  let Q := euclideanPlane ⁻¹' V
  let P := physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north u a b
  let A := nativeOpenAxisAffine north c
  let f := nativeOpenAxisReflectedW S T north c B∘microscopicEuclidean
  let sigma := nativeOpenAxisReflectedSigma S north c∘microscopicEuclidean
  let F := fun p=>Real.sqrt (conformalDot 1 sigma sigma p)
  let H := fun p=>-conformalLaplacian 1 f p
  let Ge := fun z=>‖fderiv ℝ (nativeOpenAxisReflectedSigma S north c) z‖
  let He := fun z=> -Δ (nativeOpenAxisReflectedW S T north c B) z
  let Gp := nativeOpenAxisGradient S∘physicalTargetPoint S
  let Hp := nativeOpenAxisSquareDensity S T north B∘physicalTargetPoint S
  have hup : 0<u := by dsimp [u];positivity
  have hud : u<δ := by dsimp [u];linarith
  have hM : 1≤M := nativePolarNormalization_pos S T r0 δ B d
  have hdom (p : OrbitPlane) (hp : p∈U) : 0<c+p.1 ∧ c+p.1<S.μ*Real.pi ∧ |p.2|<δ := by
    have h0 : 0<c+p.1 := by linarith [hp.1.1,ha,hr]
    have h1 : c+p.1<S.μ*Real.pi := by linarith [hp.1.2,hbnd,hr]
    exact ⟨h0,h1,(abs_le.mpr hp.2).trans_lt hud⟩
  have hVU : V⊆U := fun p hp=>⟨hp.1,(neg_nonpos.mpr hup.le).trans hp.2.1,hp.2.2⟩
  have hV : MeasurableSet V := measurableSet_Icc.prod measurableSet_Icc
  have hQ : MeasurableSet Q := hV.preimage euclideanPlane.continuous.measurable
  have hQdom (z : E₂) (hz : z∈Q) : z∈nativeOpenAxisChartDomain S c Real.pi := by
    have p := hdom (euclideanPlane z) (hVU hz)
    exact ⟨p.1,p.2.1,p.2.2.trans hδπ⟩
  obtain ⟨hK,iG,iH,_,_,bG,bH⟩ := nativeOpenAxis_extended_normalization_mass S T north
    hr hrx hry hrδ hδ hδπ hB hd hLower hUpper hb ha hab hbnd hL
  have hpre : A ⁻¹' P=Q := nativeOpenAxisHalfWindow_preimage S north c u a b
  have hmp : MeasurePreserving A volume volume := polarAffine_preserving _ _ _
  have he : MeasurableEmbedding A := (polarAffineEquiv _ _ _).measurableEmbedding
  have hG : EqOn (Gp∘A) Ge Q := fun z _=>(nativeOpenAxisReflected_sigma_gradient S north c z).symm
  have hH : EqOn (Hp∘A) He Q := fun z hz=>(nativeOpenAxisReflected_W_laplacian S T north c B (hQdom z hz)).symm
  have iGe : IntegrableOn Ge Q volume := by
    have i : IntegrableOn (Gp∘A) Q volume := by rw [←hpre];exact (hmp.integrableOn_comp_preimage he).mpr iG
    exact i.congr_fun hG hQ
  have iHe : IntegrableOn He Q volume := by
    have i : IntegrableOn (Hp∘A) Q volume := by rw [←hpre];exact (hmp.integrableOn_comp_preimage he).mpr iH
    exact i.congr_fun hH hQ
  have eGe : (∫z in Q,Ge z)=(∫z in P,Gp z) := by
    rw [←setIntegral_congr_fun hQ hG,←hpre]
    exact polarAffine_preimage_integral _ _ _ Gp P
  have eHe : (∫z in Q,He z)=(∫z in P,Hp z) := by
    rw [←setIntegral_congr_fun hQ hH,←hpre]
    exact polarAffine_preimage_integral _ _ _ Hp P
  have hpack : microscopicEuclidean ⁻¹' Q=V := by
    ext p
    change euclideanPlane (microscopicEuclidean p)∈V ↔ p∈V
    rw [microscopicEuclidean_plane]
  have hFG : EqOn (fun p=>Ge (microscopicEuclidean p)) F V := fun p _=>(raw_axis_gradient S north c p).symm
  have hHH : EqOn (fun p=>He (microscopicEuclidean p)) H V := by
    intro p hp
    have h := hdom p (hVU hp)
    exact congrArg Neg.neg (raw_axis_laplacian S T north c B h.1 h.2.1 (h.2.2.trans hδπ)).symm
  have iFV : IntegrableOn F V volume := by
    have i := (microscopicEuclidean_integrableOn Ge Q).mp iGe
    rw [hpack] at i
    exact i.congr_fun hFG hV
  have iHV : IntegrableOn H V volume := by
    have i := (microscopicEuclidean_integrableOn He Q).mp iHe
    rw [hpack] at i
    exact i.congr_fun hHH hV
  have eF : (∫p in V,F p)=(∫z in P,Gp z) := by
    rw [←setIntegral_congr_fun hV hFG,←hpack,←microscopicEuclidean_integral Ge Q,eGe]
  have eH : (∫p in V,H p)=(∫z in P,Hp z) := by
    rw [←setIntegral_congr_fun hV hHH,←hpack,←microscopicEuclidean_integral He Q,eHe]
  have hs : ContDiff ℝ ∞ sigma :=
    (nativeOpenAxisReflectedSigma_smooth S north c).comp microscopicEuclidean_smooth
  have heS : sigma∘cornerThetaReflect 0=sigma := raw_axis_even (nativeOpenAxisReflectedSigma_even S north c)
  have heW : f∘cornerThetaReflect 0=f := raw_axis_even (nativeOpenAxisReflectedW_even S T north c B)
  have hFE (p : OrbitPlane) (_ : p∈V) : F (cornerThetaReflect 0 p)=F p := by
    have H := cornerThetaReflect_dot 0 (hs.differentiable (by simp) (cornerThetaReflect 0 p))
    rw [heS] at H
    exact congrArg Real.sqrt H.symm
  have hHE (p : OrbitPlane) (hp : p∈V) : H (cornerThetaReflect 0 p)=H p := by
    have h : cornerThetaReflect 0 p∈U := by
      change p.1∈Icc (a-c) (b-c) ∧ 2*0-p.2∈Icc (-u) u
      exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2,hup]⟩
    have hd := hdom _ h
    have H := cornerThetaReflect_laplacian 0
      (raw_axis_W_smooth S T north c B hd.1 hd.2.1 (hd.2.2.trans hδπ))
    rw [heW] at H
    exact congrArg Neg.neg H.symm
  obtain ⟨iFU,eFU⟩ := cornerThetaReflect_symmetric_integral_right F (e:=0) hup.le iFV hFE
  obtain ⟨iHU,eHU⟩ := cornerThetaReflect_symmetric_integral_right H (e:=0) hup.le iHV hHE
  have hR : 2*(0:ℝ)-u= -u := by ring
  rw [hR] at iFU eFU iHU eHU
  refine ⟨hM,mul_nonneg (by norm_num) hK,axisDefectConstant_nonneg B,measurableSet_Icc.prod measurableSet_Icc,
    ?_,hs,?_,iHU,iFU,?_,?_,?_⟩
  · intro p hp
    have h:=hdom p hp
    exact raw_axis_W_smooth S T north c B h.1 h.2.1 (h.2.2.trans hδπ)
  · intro p hp
    have h:=hdom p hp
    rw [raw_axis_laplacian S T north c B h.1 h.2.1 (h.2.2.trans hδπ)]
    exact neg_nonneg.mpr (nativeOpenAxisReflectedW_superharmonic S T north c hδπ hB (hb north)
      (raw_axis_domain S c δ h.1 h.2.1 h.2.2))
  · change (∫p in U,H p)/M≤2*K
    rw [show (∫p in U,H p)=2*(∫p in V,H p) from eHU,mul_div_assoc,eH]
    exact mul_le_mul_of_nonneg_left bH (by norm_num)
  · change (∫p in U,F p)/M≤2*K
    rw [show (∫p in U,F p)=2*(∫p in V,F p) from eFU,mul_div_assoc,eF]
    exact mul_le_mul_of_nonneg_left bG (by norm_num)
  · intro p hp
    have h:=hdom p hp
    exact nativeOpenAxis_raw_reflected_defect S T north c hδ hδπ hB (hb north) h.1 h.2.1 h.2.2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
