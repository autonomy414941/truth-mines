/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWindowPoissonPromoters
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorConformalSource
import Mathlib.Tactic

/-! One actual four-field Hölder gain on the remaining physical
windows. The original local logarithm cutoff is kept fixed. The
horizon uses the true four-dimensional density and three-dimensional
regular field lifts; the interior uses ordinary planar equations.
Raw twist Y replaces the angularly divided field in both charts. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Function
open scoped ContDiff NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem packedMeridian (f:E₂→ℝ):(f∘microscopicEuclidean)∘euclideanPlane=f:=by
  funext z
  exact congrArg f (microscopicEuclidean_leftInv z)

private theorem packedSingleEven {f:E₂→ℝ}{b:ℝ}
    (h:∀x y:ℝ,f (microscopicEuclidean (-x,y))=f (microscopicEuclidean (x,y))):
    UnitWindowSingleEvenOn (f∘microscopicEuclidean) 0 b:=by
  intro d s _ _
  exact h d s

private theorem packedReflect_smooth {f:E₂→ℝ}(fs:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (f∘microscopicEuclidean):=fs.comp microscopicEuclidean_smooth

private theorem windowCoord_le {r:ℝ}{z:E₂}(hz:z∈closedBall 0 r)(i:Fin 2):
    |z i|≤r:=
  (show |z i|≤‖z‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans
    (mem_closedBall_zero_iff.mp hz)

private theorem horizonRadial4_le (z:E₄):(radialPoint4 z).1≤‖z‖:=by
  change ‖radialProj4 z‖≤‖z‖
  nlinarith [radialSplit4_norm_sq z,norm_nonneg (radialProj4 z),norm_nonneg z,sq_nonneg (z 3)]

private theorem horizonRadial4_tangent_le (z:E₄):|(radialPoint4 z).2|≤‖z‖:=by
  change |z 3|≤‖z‖
  exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (3:Fin 4))

private theorem horizonRadial3_tangent_le (z:E₃):|(radialPoint z).2|≤‖z‖:=by
  change |z 2|≤‖z‖
  exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (2:Fin 3))

/-- One common gain on the actual horizon chart with the original
cutoff length r0, including its reflected radial axis. -/
theorem horizonWindow_H_gain (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {Λ r N a b:ℝ}(hr:0<r)(hr1:r≤1/16)(hN:0≤N)(ha:0<a):
    ∃N'≥0,∀(S:Space)(T:GlobalTwist S)(right:Bool)(d r0:ℝ),
      S.Λ=Λ→0<r0→2*r0<d→d+2*r0<Real.pi→2*r<S.μ*Real.pi→2*r≤r0→
      let A:=horizonTranslatedOrbit S right d
      let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
      let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
      let Y:=T.Y∘A∘euclideanPlane
      let σ:=S.a∘A∘euclideanPlane
      PhysicalWindowHolderData (m+1) α q v Y σ r N a b→
      PhysicalWindowHolderData (m+2) α q v Y σ (r/65536) N' a b:=by
  obtain ⟨Cq,hCq,Hq⟩:=exists_localWindow_lift4_promoter m hα hα₁ (b:=r/2)
    (by linarith) (by linarith)
  obtain ⟨Cv,hCv,Hv⟩:=exists_localWindow_lift3_promoter m hα hα₁ (b:=r/32)
    (by linarith) (by linarith)
  obtain ⟨Cy,hCy,HY⟩:=exists_localWindow_lift3_promoter m hα hα₁ (b:=r/512)
    (by linarith) (by linarith)
  obtain ⟨Cs,hCs,HS⟩:=exists_localWindow_planar_promoter m hα hα₁ (b:=r/8192)
    (by linarith)
  obtain ⟨N',hN',HG⟩:=physicalWindow_H_gain (Λ:=Λ) (b:=b) m hα hα₁.le hr hr1 hN ha
    hCq hCv hCy hCs false 0 (some 0) none
  refine ⟨N',hN',?_⟩
  intro S T right d r0 hΛ hr0 hd hd' hRx hRy
  subst Λ
  let A:=horizonTranslatedOrbit S right d
  let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
  let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
  let Y:=T.Y∘A∘euclideanPlane
  let σ:=S.a∘A∘euclideanPlane
  change PhysicalWindowHolderData (m+1) α q v Y σ r N a b→_
  intro H
  let Q:=unitWindowPotential S.Λ σ
  let Tk:=twistEnergy S T∘A∘euclideanPlane
  let K:=unitWindowKineticSource false 0 v Y
  let Fq:=fun x=> -Q x*q x
  let Fv:=unitWindowRegularLogSource false q v Q Tk 0
  let FY:=unitWindowFourthTwistSource q v Y 0 0
  let Gv:=unitWindowRegularLogSource false q v Q K 0
  obtain ⟨qs,_,qe,_,EqQ⟩:=horizonWindow_density_source S T right
    (d:=d) (by linarith) (by linarith)
  have qs':ContDiff ℝ ∞ q:=qs
  have qe':∀x y:ℝ,q (microscopicEuclidean (-x,y))=q (microscopicEuclidean (x,y)):=qe
  have vs:ContDiff ℝ ∞ v:=(horizonTranslatedVLog_smooth S right hr0 hd hd').comp euclideanPlane.contDiff
  have Ys:ContDiff ℝ ∞ Y:=(T.smooth.comp (horizonTranslatedOrbit_smooth S right d)).comp euclideanPlane.contDiff
  have ss:ContDiff ℝ ∞ σ:=(S.a_smooth.comp (horizonTranslatedOrbit_smooth S right d)).comp euclideanPlane.contDiff
  have ve':∀x y:ℝ,v (microscopicEuclidean (-x,y))=v (microscopicEuclidean (x,y)):=by
    intro x y
    simpa only [v,Function.comp_apply,microscopicEuclidean_plane] using horizonTranslatedVLog_even S right d r0 x y
  have Ye':∀x y:ℝ,Y (microscopicEuclidean (-x,y))=Y (microscopicEuclidean (x,y)):=by
    intro x y
    simp only [Y,Function.comp_apply,microscopicEuclidean_plane]
    exact horizonTwist_even S T right x (d+y)
  have hTk:EqOn Tk K (closedBall 0 r):=by
    intro z hz
    exact horizonWindow_kinetic_source S T right hr0 hd hd' hr (by linarith)
      z (windowCoord_le hz 0) ((windowCoord_le hz 1).trans (by linarith))
  have hFe:=horizonWindow_sources_even S T right hr0 hd hd'
  have Fqe:∀x y:ℝ,Fq (microscopicEuclidean (-x,y))=Fq (microscopicEuclidean (x,y)):=
    fun x y=>(hFe x y).1
  have Fve:∀x y:ℝ,Fv (microscopicEuclidean (-x,y))=Fv (microscopicEuclidean (x,y)):=
    fun x y=>(hFe x y).2.1
  have FYe:∀x y:ℝ,FY (microscopicEuclidean (-x,y))=FY (microscopicEuclidean (x,y)):=
    fun x y=>(hFe x y).2.2
  have qEq:∀z∈ball (0:E₄) (r/2/2),Δ (lift4 (q∘microscopicEuclidean)) z=
      lift4 (Fq∘microscopicEuclidean) z:=by
    intro z hz
    have hn:=mem_ball_zero_iff.mp hz
    have hx: (radialPoint4 z).1<S.μ*Real.pi:=(horizonRadial4_le z).trans_lt (by linarith)
    have hy:d+(radialPoint4 z).2∈Ioo (0:ℝ) Real.pi:=by
      have h:|(radialPoint4 z).2|≤‖z‖:=horizonRadial4_tangent_le z
      exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
    have Eq:= (EqQ z hx hy).2
    exact Eq
  have vYeq(z:E₃)(hz:‖z‖<r):
      Δ (lift3 (v∘microscopicEuclidean)) z=lift3 (Fv∘microscopicEuclidean) z∧
      Δ (lift3 (Y∘microscopicEuclidean)) z=lift3 (FY∘microscopicEuclidean) z:=by
    have hx:(radialPoint z).1≤r:=(radialProj_norm_le z).trans hz.le
    have hy:(radialPoint z).2∈Icc (-r0) r0:=by
      have h:=horizonRadial3_tangent_le z
      exact abs_le.mp (h.trans (by linarith))
    exact horizonWindow_regular_sources S T right hr0 hd hd' hr (by linarith) z hx hy
  have Pq:LocalWindowPoissonPromoter m α q Fq (r/2) Cq:=by
    have P:=Hq (q∘microscopicEuclidean) (Fq∘microscopicEuclidean) Fq
      (packedSingleEven qe') (packedSingleEven Fqe)
      (by rw [packedMeridian]; exact fun _ _=>rfl)
      ((lift4_smooth (packedReflect_smooth qs') qe').of_le (by simp)) qEq
    simpa only [packedMeridian] using P
  have Pv:LocalWindowPoissonPromoter m α v Gv (r/32) Cv:=by
    have E:EqOn ((Fv∘microscopicEuclidean)∘euclideanPlane) Gv (closedBall 0 (r/32)):=by
      rw [packedMeridian]
      intro z hz
      have hz':z∈closedBall (0:E₂) r:=closedBall_subset_closedBall (by linarith) hz
      simp only [Fv,Gv,unitWindowRegularLogSource,hTk hz']
    have P:=Hv (v∘microscopicEuclidean) (Fv∘microscopicEuclidean) Gv
      (packedSingleEven ve') (packedSingleEven Fve) E
      ((lift3_smooth (packedReflect_smooth vs) ve').of_le (by simp))
      (fun z hz=>(vYeq z (by linarith [mem_ball_zero_iff.mp hz])).1)
    simpa only [packedMeridian] using P
  have Py:LocalWindowPoissonPromoter m α Y FY (r/512) Cy:=by
    have P:=HY (Y∘microscopicEuclidean) (FY∘microscopicEuclidean) FY
      (packedSingleEven Ye') (packedSingleEven FYe)
      (by rw [packedMeridian]; exact fun _ _=>rfl)
      ((lift3_smooth (packedReflect_smooth Ys) Ye').of_le (by simp))
      (fun z hz=>(vYeq z (by linarith [mem_ball_zero_iff.mp hz])).2)
    simpa only [packedMeridian] using P
  obtain ⟨hX,hXs,_,hXfac,heS,_⟩:=horizonWindow_conformal_source S T right hr0 hd hd' hr hRx hRy
  let ell:=fun x=>Real.log (q x)-v x
  let Gs:=unitWindowConformalSource v ell K hX 0
  have Ps:LocalWindowPoissonPromoter m α σ Gs (r/8192) Cs:=by
    apply HS σ Gs (ss.of_le (by simp))
    intro z hz
    have hz':z∈ball (0:E₂) r:=ball_subset_ball (by linarith) hz
    have he:=heS hz'
    change Δ σ z=unitWindowConformalSource v ell Tk hX 0 z at he
    simpa only [Gs,unitWindowConformalSource,hTk (ball_subset_closedBall hz')] using he
  have P:WindowGainPromoters m α S.Λ false 0 q v Y σ 0 0 hX 0 r Cq Cv Cy Cs:=
    ⟨Pq,Pv,Py,Ps⟩
  exact HG q v Y σ 0 0 hX 0 H rfl rfl
    ⟨hXs.continuous.continuousOn,fun z _=>hXfac z⟩ rfl P

private theorem interiorWindow_mem {S:Space}{c z:E₂}{r r0:ℝ}
    (hr:0<r)(hr0:2*r≤r0)(hd:2*r0<c 0)(hd':c 0+2*r0<Real.pi)
    (hx:2*r<c 1)(hx':c 1+2*r<S.μ*Real.pi)(hz:z∈closedBall 0 r):
    interiorAxialChart S c z∈Exterior:=by
  have h0:=abs_le.mp (windowCoord_le hz 0)
  have h1:=abs_le.mp (windowCoord_le hz 1)
  unfold interiorAxialChart
  rw [nativeOpenAxisNormalChart_coords]
  change (0<(0+(z 1+c 1))/S.μ∧(0+(z 1+c 1))/S.μ<Real.pi)∧
    (0<z 0+c 0∧z 0+c 0<Real.pi)
  exact ⟨⟨div_pos (by linarith) S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by linarith)⟩,
    by constructor <;> linarith⟩

/-- One common gain in the actual ordinary interior, with neither
normal derivative quotient and the original cutoff length unchanged. -/
theorem interiorWindow_H_gain (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {Λ r N a b:ℝ}(hr:0<r)(hr1:r≤1/16)(hN:0≤N)(ha:0<a):
    ∃N'≥0,∀(S:Space)(T:GlobalTwist S)(c:E₂)(r0:ℝ),
      S.Λ=Λ→0<r0→2*r0<c 0→c 0+2*r0<Real.pi→
      2*r<c 1→c 1+2*r<S.μ*Real.pi→2*r≤r0→
      let A:=interiorAxialChart S c
      let q:=densityNormalizedAt (interiorAxialDensity S c) 0
      let v:=interiorAxialVLog S c r0
      let Y:=T.Y∘A
      let σ:=S.a∘A
      PhysicalWindowHolderData (m+1) α q v Y σ r N a b→
      PhysicalWindowHolderData (m+2) α q v Y σ (r/65536) N' a b:=by
  obtain ⟨Cq,hCq,Hq⟩:=exists_localWindow_planar_promoter m hα hα₁ (b:=r/2) (by linarith)
  obtain ⟨Cv,hCv,Hv⟩:=exists_localWindow_planar_promoter m hα hα₁ (b:=r/32) (by linarith)
  obtain ⟨Cy,hCy,HY⟩:=exists_localWindow_planar_promoter m hα hα₁ (b:=r/512) (by linarith)
  obtain ⟨Cs,hCs,HS⟩:=exists_localWindow_planar_promoter m hα hα₁ (b:=r/8192) (by linarith)
  obtain ⟨N',hN',HG⟩:=physicalWindow_H_gain (Λ:=Λ) (b:=b) m hα hα₁.le hr hr1 hN ha
    hCq hCv hCy hCs false 0 none none
  refine ⟨N',hN',?_⟩
  intro S T c r0 hΛ hr0 hd hd' hx hx' hR0
  subst Λ
  let A:=interiorAxialChart S c
  let q:=densityNormalizedAt (interiorAxialDensity S c) 0
  let v:=interiorAxialVLog S c r0
  let Y:=T.Y∘A
  let σ:=S.a∘A
  change PhysicalWindowHolderData (m+1) α q v Y σ r N a b→_
  intro H
  let Q:=unitWindowPotential S.Λ σ
  let Tk:=twistEnergy S T∘A
  let K:=unitWindowKineticSource false 0 v Y
  have hDom(z:E₂)(hz:z∈closedBall 0 r):A z∈Exterior:=
    interiorWindow_mem hr hR0 hd hd' hx hx' hz
  have hc:A 0∈Exterior:=hDom 0 (mem_closedBall_self hr.le)
  obtain ⟨qs,_,_,EqQ⟩:=interiorWindow_density_source S T c hc
  have qs':ContDiff ℝ ∞ q:=qs
  have As:ContDiff ℝ ∞ A:=(nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have vs:=interiorAxialVLog_smooth S c hr0 hd hd'
  have Ys:=T.smooth.comp As
  have ss:=S.a_smooth.comp As
  have hSmall(z:E₂)(hz:z∈closedBall 0 r):|z 0|<r0:=
    (windowCoord_le hz 0).trans_lt (by linarith)
  have hTk:EqOn Tk K (closedBall 0 r):=by
    intro z hz
    exact interiorWindow_kinetic_source S T c hr0 hd hd' (hSmall z hz) (hDom z hz)
  have vYeq(z:E₂)(hz:z∈closedBall 0 r):
      Δ v z=unitWindowRegularLogSource false q v Q K 0 z∧
      Δ Y z=unitWindowFourthTwistSource q v Y 0 0 z:=by
    have H:=interiorWindow_regular_sources S T c hr0 hd hd' hc (hSmall z hz) (hDom z hz)
    change Δ v z=unitWindowRegularLogSource false q v Q Tk 0 z∧
      Δ Y z=unitWindowFourthTwistSource q v Y 0 0 z at H
    simpa only [unitWindowRegularLogSource,hTk hz] using H
  have Pq:LocalWindowPoissonPromoter m α q (fun z=> -Q z*q z) (r/2) Cq:=
    Hq q _ (qs'.of_le (by simp)) (fun z _=>EqQ z)
  have Pv:LocalWindowPoissonPromoter m α v (unitWindowRegularLogSource false q v Q K 0) (r/32) Cv:=
    Hv v _ (vs.of_le (by simp))
      (fun z hz=>(vYeq z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))).1)
  have Py:LocalWindowPoissonPromoter m α Y (unitWindowFourthTwistSource q v Y 0 0) (r/512) Cy:=
    HY Y _ (Ys.of_le (by simp))
      (fun z hz=>(vYeq z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))).2)
  have Pσ:LocalWindowPoissonPromoter m α σ
      (unitWindowConformalSource v (fun z=>Real.log (q z)-v z) K 0 0) (r/8192) Cs:=by
    apply HS σ _ (ss.of_le (by simp))
    intro z hz
    have hz':z∈ball (0:E₂) r:=ball_subset_ball (by linarith) hz
    have he:=interiorWindow_conformal_source S T c hr0 hd hd' hr hx hx' hR0 hz'
    change Δ σ z=unitWindowConformalSource v (fun z=>Real.log (q z)-v z) Tk 0 0 z at he
    simpa only [unitWindowConformalSource,hTk (ball_subset_closedBall hz')] using he
  exact HG q v Y σ 0 0 0 0 H rfl rfl rfl rfl ⟨Pq,Pv,Py,Pσ⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
