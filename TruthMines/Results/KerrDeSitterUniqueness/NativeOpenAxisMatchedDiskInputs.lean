/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisAnchoredMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedRegular
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapse
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import Mathlib.Tactic

/-! # Actual matched disk inputs at an ordinary open axis

The genuine previously anchored square is large enough to contain the
smaller signed physical disk. Its value moments, regular energy and
raw superharmonic source moments give the corresponding ordinary
integrals of the matched scalar fields. The reference subtraction is
literal and leaves their local derivatives unchanged.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem small_axis_disk_subset_square {r0:ℝ}(hr:0<r0):
    ball (0:E₂) (4*(r0/2048))⊆nativeOpenAxisPackedSquare (r0/128):=by
  intro z hz
  have hN:‖z‖<4*(r0/2048):=by simpa only [mem_ball,dist_zero_right] using hz
  have h(i:Fin 2):|z i|≤4*(r0/2048):=
    (microscopic_coordinate_abs_le z i).trans hN.le
  have hx:=abs_le.mp (h 0)
  have hy:=abs_le.mp (h 1)
  exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,
    ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

private theorem small_axis_disk_domain (S:Space){r0 δ c:ℝ}
    (hr:0<r0)(hrδ:r0≤δ)(hc:r0/4≤c)(hc':c≤S.μ*Real.pi-r0/4):
    ball (0:E₂) (4*(r0/2048))⊆nativeOpenAxisChartDomain S c δ:=by
  intro z hz
  have hN:‖z‖<4*(r0/2048):=by simpa only [mem_ball,dist_zero_right] using hz
  have hx:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hN)
  have hy:|z 1|<4*(r0/2048):=(microscopic_coordinate_abs_le z 1).trans_lt hN
  exact ⟨by linarith [hx.1],by linarith [hx.2],by linarith⟩

/-- The actual reflected normalized twist on the signed chart inherits
the physical positive-collar bound, by its genuine normal parity. -/
private theorem signed_axis_chart_twist_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {c δ B:ℝ}(hb:∀p∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north p|≤B)
    {z:E₂}(hz:z∈nativeOpenAxisChartDomain S c δ):
    |nativeAxisNormalizedTwist S T north (nativeOpenAxisChart S north c z)|≤B:=by
  let b:=nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c
  have hp(w:E₂)(hw:w∈nativeOpenAxisChartDomain S c δ)(hw₁:0≤w 1):|b w|≤B:=by
    let p:=nativeOpenAxisChart S north c w
    have hx:p.1∈Ioo (0:ℝ) Real.pi:=by
      rw [show p.1=(c+w 0)/S.μ by rw [show p=nativeOpenAxisChart S north c w from rfl,nativeOpenAxisChart_coords]]
      exact ⟨div_pos hw.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hw.2.1])⟩
    have hy:w 1<δ:=(le_abs_self _).trans_lt hw.2.2
    have hpc:p∈relativeAxisCollar north δ:=by
      refine ⟨Ioo_subset_Icc_self hx,?_⟩
      rw [show p.2=(if north then w 1 else Real.pi-w 1) by
        rw [show p=nativeOpenAxisChart S north c w from rfl,nativeOpenAxisChart_coords]]
      cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] <;>
        constructor <;> linarith
    exact hb p hpc
  change |b z|≤B
  by_cases hy:0≤z 1
  · exact hp z hz hy
  · let w:=polarAffine 0 0 true z
    have hw:w∈nativeOpenAxisChartDomain S c δ:=nativeOpenAxisChartDomain_reflected S c δ hz
    have hw₁:0≤w 1:=by dsimp [w];rw [(polarAffine_coords 0 0 true z).2];simp;linarith
    have he:b∘polarAffine 0 0 true=b:=
      axis_native_even S north c (nativeAxisNormalizedTwist S T north)
        (fun x y=>(nativeAxisNormalizedTwist_reflected S T north x y).2.2)
    have H:=hp w hw hw₁
    rwa [show b w=b z from congrFun he z] at H

private theorem axis_matched_abs_le_threeHalves (x:ℝ):|x|≤1+|x|^(3/2:ℝ):=by
  by_cases hx:|x|≤1
  · linarith [Real.rpow_nonneg (abs_nonneg x) (3/2:ℝ)]
  · have h:|x|^(1:ℝ)≤|x|^(3/2:ℝ):=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by norm_num)
    rw [Real.rpow_one] at h
    linarith

private theorem axis_matched_abs_le_square (x:ℝ):|x|≤1+x^2:=by
  nlinarith [sq_nonneg (|x|-1),sq_abs x]

private theorem axis_gradSq_sub_const (a:E₂→ℝ)(m:ℝ)(z:E₂):
    gradSq (fun y=>a y-m) z=‖planarGradient a z‖^2:=by
  unfold gradSq partialDeriv
  rw [EuclideanSpace.norm_sq_eq]
  simp [planarGradient,partialDeriv,fderiv_sub_const,Real.norm_eq_abs,sq_abs]

/-- Conditional matched ordinary-axis disk inputs at the smaller
literal physical radius r0/2048. The actual value-anchor, raw
normalization ceiling, and regular gradient bounds are retained. -/
theorem nativeOpenAxis_matched_disk_inputs {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃N≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      (r0≤S.μ*Real.pi/2) → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let W:=nativeOpenAxisReflectedW S T north c B
      let σ:=nativeOpenAxisReflectedSigma S north c
      let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      let q:=fun z=>W z-m
      let p:=fun z=>a z-m
      let Q:=fun z=>2*S.Λ*Real.exp (2*σ z)
      let V:=ball (0:E₂) (3*R)
      ContDiffOn ℝ ∞ q (ball 0 (4*R))∧ContDiffOn ℝ ∞ p (ball 0 (4*R))∧
      (∀z∈V,Δ q z≤0)∧
      (IntegrableOn (fun z=>|q z|) V∧(∫z in V,|q z|)≤N)∧
      (IntegrableOn (fun z=>|p z|) V∧(∫z in V,|p z|)≤N)∧
      (IntegrableOn (gradSq p) V∧(∫z in V,gradSq p z)≤N)∧
      (IntegrableOn (fun z=>-Δ q z) V∧(∫z in V,-Δ q z)≤N)∧
      (∀z∈V,σ z≤q z-p z+retainedCorrectionBound B)∧
      (∀z:E₂,Q z=2*targetPotential (actualTargetBackground S T) (nativeOpenAxisChart S north c z)):=by
  let R:=r0/2048
  let R₀:=r0/128
  let V:=ball (0:E₂) (3*R)
  have hR:0<R:=by dsimp [R];positivity
  have hR₀:0<R₀:=by dsimp [R₀];positivity
  have hVV:V⊆ball (0:E₂) (4*R):=ball_subset_ball (by linarith)
  have hVraw:V⊆ball (0:E₂) (3*R₀):=ball_subset_ball (by dsimp [R,R₀];linarith)
  have hSraw:ball (0:E₂) (4*R)⊆ball 0 (4*R₀):=ball_subset_ball (by dsimp [R,R₀];linarith)
  have hVK:V⊆nativeOpenAxisPackedSquare R₀:=hVV.trans (small_axis_disk_subset_square hr)
  obtain ⟨N₀,hN₀,Hanchor⟩:=nativeOpenAxis_anchored_square_moments
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨N₁,hN₁,Hraw⟩:=nativeOpenAxis_raw_disk_moments hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨N₂,hN₂,Hreg⟩:=nativeOpenAxis_regular_disk_energy_bounds hr hry hrδ hδ hδπ hB hMmax
  let N:=volume.real V+N₀+N₁+N₂
  have hN:0≤N:=by dsimp [N];positivity
  refine ⟨N,hN,?_⟩
  intro S T north c hS hT hAL hAR hrx hc hc' hb hMM
  dsimp only
  let D:=nativeOpenAxisReferenceDisk (r0/4)
  let W:=nativeOpenAxisReflectedW S T north c B
  let σ:=nativeOpenAxisReflectedSigma S north c
  let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  let m:=(∫z in D,f z)/volume.real D
  let q:=fun z=>W z-m
  let p:=fun z=>a z-m
  let b:=nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c
  obtain ⟨iq0,bq0,_,_,ip0,bp0⟩:=Hanchor S T north c hS hT hAL hAR hrx hc hc' hb hMM
  obtain ⟨Ws,_,⟨iH,bH⟩,_,_,_,_,_⟩:=Hraw S T north c hrx hc hc' hb hMM
  obtain ⟨as,_,_,ia,_,_,_,ba,_,_⟩:=Hreg S T north c hrx hc hc' hb hMM
  have qs:ContDiffOn ℝ ∞ q (ball 0 (4*R)):=(Ws.mono hSraw).sub contDiffOn_const
  have ps:ContDiffOn ℝ ∞ p (ball 0 (4*R)):=(as.mono hSraw).sub contDiffOn_const
  have hVdom:V⊆nativeOpenAxisChartDomain S c δ:=hVV.trans (small_axis_disk_domain S hr hrδ hc hc')
  have hLap(z:E₂)(hz:z∈V):Δ q z=Δ W z:=by
    have hW:ContDiffAt ℝ ∞ W z:=Ws.contDiffAt (isOpen_ball.mem_nhds (hSraw (hVV hz)))
    have he:q=W-(fun _:E₂=>m):=rfl
    rw [he,(hW.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=m)),
      InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
  have hSign(z:E₂)(hz:z∈V):Δ q z≤0:=by
    rw [hLap z hz]
    exact nativeOpenAxisReflectedW_superharmonic S T north c hδπ hB (hb north) (hVdom hz)
  have hcl:closedBall (0:E₂) (3*R)⊆ball 0 (4*R):=closedBall_subset_ball (by linarith)
  have iq:IntegrableOn (fun z=>|q z|) V:=
    (((qs.continuousOn.mono hcl).abs).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have ip:IntegrableOn (fun z=>|p z|) V:=
    (((ps.continuousOn.mono hcl).abs).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have iqP:IntegrableOn (fun z=>|q z|^(3/2:ℝ)) V:=iq0.mono_set hVK
  have ipP:IntegrableOn (fun z=>(p z)^2) V:=ip0.mono_set hVK
  have hqP:(∫z in V,|q z|^(3/2:ℝ))≤N₀:=
    (setIntegral_mono_set iq0 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _) hVK.eventuallySubset).trans bq0
  have hpP:(∫z in V,(p z)^2)≤N₀:=
    (setIntegral_mono_set ip0 (Eventually.of_forall fun _=>sq_nonneg _) hVK.eventuallySubset).trans bp0
  have iOne:IntegrableOn (fun _:E₂=>(1:ℝ)) V:=integrableOn_const measure_ball_lt_top.ne
  have hOne:(∫z in V,(1:ℝ))=volume.real V:=by simp [measureReal_def]
  have qbound:(∫z in V,|q z|)≤N:=by
    calc
      _≤∫z in V,1+|q z|^(3/2:ℝ):=
        setIntegral_mono_on iq (iOne.add iqP) measurableSet_ball (fun z _=>axis_matched_abs_le_threeHalves (q z))
      _=volume.real V+∫z in V,|q z|^(3/2:ℝ):=by rw [integral_add iOne iqP,hOne]
      _≤N:=by dsimp [N];linarith
  have pbound:(∫z in V,|p z|)≤N:=by
    calc
      _≤∫z in V,1+(p z)^2:=
        setIntegral_mono_on ip (iOne.add ipP) measurableSet_ball (fun z _=>axis_matched_abs_le_square (p z))
      _=volume.real V+∫z in V,(p z)^2:=by rw [integral_add iOne ipP,hOne]
      _≤N:=by dsimp [N];linarith
  have hgrad(z:E₂):gradSq p z=‖planarGradient a z‖^2:=axis_gradSq_sub_const a m z
  have ig:IntegrableOn (gradSq p) V:=(ia.mono_set hVraw).congr_fun (fun z _=>(hgrad z).symm) measurableSet_ball
  have bg:(∫z in V,gradSq p z)≤N:=by
    simp_rw [hgrad]
    have H: (∫z in V,‖planarGradient a z‖^2)≤N₂:=
      (setIntegral_mono_set ia (Eventually.of_forall fun _=>sq_nonneg _) hVraw.eventuallySubset).trans ba
    exact H.trans (by dsimp only [N];linarith [show 0≤volume.real V by positivity])
  have hsource(z:E₂)(hz:z∈V):|Δ W z|= -Δ q z:=by rw [←hLap z hz,abs_of_nonpos (hSign z hz)]
  have iSource:IntegrableOn (fun z=>-Δ q z) V:=
    (iH.mono_set hVraw).congr_fun hsource measurableSet_ball
  have bSource:(∫z in V,-Δ q z)≤N:=by
    rw [←setIntegral_congr_fun measurableSet_ball hsource]
    have H:(∫z in V,|Δ W z|)≤N₁:=
      (setIntegral_mono_set iH (Eventually.of_forall fun _=>abs_nonneg _) hVraw.eventuallySubset).trans bH
    exact H.trans (by dsimp only [N];linarith [show 0≤volume.real V by positivity])
  refine ⟨qs,ps,hSign,⟨iq,qbound⟩,⟨ip,pbound⟩,⟨ig,bg⟩,⟨iSource,bSource⟩,?_,?_⟩
  · intro z hz
    have hb':|b z|≤B:=signed_axis_chart_twist_bound S T north (hb north) (hVdom hz)
    have hb2:(b z)^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb' 2
    have hcorr:Real.log (1+(b z)^2)+axisSquareEta B*(b z)^2≤retainedCorrectionBound B:=by
      unfold retainedCorrectionBound
      exact add_le_add (Real.log_le_log (by positivity) (by linarith))
        (mul_le_mul_of_nonneg_left hb2 (axisSquareEta_pos B).le)
    have he:σ z=q z-p z+(Real.log (1+(b z)^2)+axisSquareEta B*(b z)^2):=by
      dsimp [σ,q,p,W,a,b,nativeOpenAxisReflectedSigma,nativeOpenAxisReflectedW,
        nativeAxisSquarePotential,nativeAxisBasePotential]
      ring
    change σ z≤q z-p z+retainedCorrectionBound B
    linarith
  · intro z
    change 2*S.Λ*Real.exp (2*S.a (nativeOpenAxisChart S north c z))=_
    rw [actualTargetPotential_eq]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
