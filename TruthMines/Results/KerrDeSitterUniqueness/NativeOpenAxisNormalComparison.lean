/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReferenceDensityAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReferenceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskFrameBochner
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeNormalComparison

/-! # Actual ordinary-axis density comparison in the matched gauge

The actual potential moment is transferred by the measure-preserving
normal coordinate swap. The original ordinary-axis reference mean
gives a positive interior anchor at a fixed height. With the existing
odd-density comparison this bounds the matched density and its actual
inward derivative on a small signed disk. A local potential moment
is an explicit input, not inferred from boundary geometry.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nativeOpenAxisNormalMatchedDensity (S : Space) (north : Bool) (c m : ℝ) (z : E₂) : ℝ :=
  nativeOpenAxisNormalDensity S north c z/Real.exp m

theorem nativeOpenAxisNormalMatchedDensity_smooth (S : Space) (north : Bool) (c m : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisNormalMatchedDensity S north c m) :=
  (nativeOpenAxisNormalDensity_smooth S north c).div_const _

/-- The constant matching scale retains the true PDE on the full reflected plane. -/
theorem nativeOpenAxisNormalMatchedDensity_equation (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) (z : E₂) :
    Δ (nativeOpenAxisNormalMatchedDensity S north c m) z=
      -(nativeOpenAxisNormalPotential S north c z*nativeOpenAxisNormalMatchedDensity S north c m z) := by
  let f:=nativeOpenAxisNormalDensity S north c
  have E:nativeOpenAxisNormalMatchedDensity S north c m=fun w=>(Real.exp m)⁻¹*f w:=by
    funext w
    simp [nativeOpenAxisNormalMatchedDensity,f,div_eq_mul_inv,mul_comm]
  rw [E,planar_laplacian_const_mul (nativeOpenAxisNormalDensity_smooth S north c)]
  change (Real.exp m)⁻¹*Δ f z=_
  rw [nativeOpenAxisNormalDensity_equation S T north c]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The real normal/tangential coordinate swap preserves the actual
ordinary integral of the physical potential power. -/
theorem nativeOpenAxis_normalPotential_moment (S : Space) (north : Bool) (c s h pExp : ℝ) :
    (∫z in ball (microscopicEuclidean (0,s)) h,|nativeOpenAxisNormalPotential S north c z|^pExp)=
      ∫z in ball (microscopicEuclidean (s,0)) h,
        |2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)|^pExp := by
  let E:=cornerNormalPlaneEquiv false
  let v:=microscopicEuclidean (0,s)
  let w:=microscopicEuclidean (s,0)
  have hE(z:E₂):E z=axisNormalSwap z:=cornerNormalPlaneEquiv_apply false z
  have he:E v=w:=by rw [hE,axisNormalSwap_apply];rfl
  have hpre:E⁻¹' ball w h=ball v h:=by
    rw [←he]
    exact cornerNormalPlaneEquiv_preimage_ball false v h
  have hq(z:E₂):nativeOpenAxisNormalPotential S north c z=
      2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c (E z)):=by
    rw [hE]
    rfl
  have hpres:MeasurePreserving E volume volume:=cornerNormalPlaneEquiv_preserving false
  change (∫z in ball v h,|nativeOpenAxisNormalPotential S north c z|^pExp)=_
  simp_rw [hq]
  rw [←hpre]
  conv_rhs=>rw [←hpres.map_eq,setIntegral_map_equiv]

/-- Uniform comparison conditional on the actual potential moment.
The observation radius and the two positive comparison levels are
chosen before the particular solution and its reference mean. -/
theorem nativeOpenAxis_matched_normal_comparison_of_lp {Λ J r0 h M pExp : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (hr : 0<r0) (hry : r0≤Real.pi/2)
    (hh : 0<h) (hhR : h≤(r0/2048)/32) (hM : 0≤M) (hpExp : 1<pExp) :
    ∃a>0,a≤h/8∧∃m₀>0,∃C≥0,
      ∀ (S : Space) (T : GlobalTwist S) (north : Bool) (c : ℝ),
      S.Λ=Λ → T.J=J → r0≤S.μ*Real.pi/2 → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      ∀s:ℝ, |s|≤2*(r0/2048) →
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let g:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,g z)/volume.real D
      let y:=microscopicEuclidean (0,s)
      let f:=nativeOpenAxisNormalDensity S north c
      let Q:=fun z=>2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)
      (∫z in ball (microscopicEuclidean (s,0)) h,|Q z|^pExp)≤M →
      (∀z∈closedBall y a,|f z/Real.exp m|≤C) ∧
      (∀x v:ℝ,0<x → microscopicEuclidean (x,v)∈closedBall y a →
        m₀*x≤f (microscopicEuclidean (x,v))/Real.exp m∧
        f (microscopicEuclidean (x,v))/Real.exp m≤C*x) ∧
      (∀v:ℝ,microscopicEuclidean (0,v)∈closedBall y a →
        m₀≤partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m∧
        partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m≤C) := by
  obtain ⟨b,hb,hb8,H⟩:=retainedOddDensity_normal_comparison_lp hM hpExp
  let a:=h*b
  have ha:0<a:=mul_pos hh hb
  have ha8:a≤h/8:=by
    have K:=mul_le_mul_of_nonneg_left hb8 hh.le
    dsimp [a]
    linarith
  have ha1:a≤1:=by linarith [Real.pi_lt_four,hry,hhR]
  have haR:a≤r0/2048:=by linarith [hhR,hr]
  obtain ⟨L,hL,Hanchor⟩:=nativeOpenAxis_reference_density_anchor_bounds hΛ hJ hr hry ha haR
  let m₀:=Real.exp (-L)/(512*a)/512
  let C:=512*(512*Real.exp L/a)
  refine ⟨a,ha,ha8,m₀,by dsimp [m₀];positivity,C,by dsimp [C];positivity,?_⟩
  intro S T north c hS hT hrx hc hc' s hs D g m y f Q hMom
  have he:=Real.exp_pos m
  have hh':0<2*h:=by positivity
  have hπ:2*h≤Real.pi/2:=by linarith [hhR,hry]
  have hh2:2*h≤2:=by linarith [Real.pi_lt_four,hπ]
  have hs' := abs_le.mp hs
  have hleft:0<c+s-2*h:=by linarith [hc,hs'.1,hhR,hr]
  have hright:c+s+2*h<S.μ*Real.pi:=by linarith [hc',hs'.2,hhR,hr]
  let V:=nativeOpenAxisNormalPotential S north c
  have data:=nativeOpenAxis_retainedOddDensityData S T north c hh' hπ hleft hright
  have HM:(∫z in ball y ((2*h)/2),|V z|^pExp)≤M:=by
    rw [show 2*h/2=h by ring]
    exact (nativeOpenAxis_normalPotential_moment S north c s h pExp).trans_le hMom
  have K:=H f V s (2*h) hh' hh2 data HM
  have K1:(∀x v:ℝ,0<x → microscopicEuclidean (x,v)∈closedBall y a → x*partialDeriv 0 f y/512≤f (microscopicEuclidean (x,v))∧
      f (microscopicEuclidean (x,v))≤512*x*partialDeriv 0 f y):=by
    simpa only [show 2*h*b/2=a by dsimp [a];ring] using K.1
  have K2:(∀v:ℝ,microscopicEuclidean (0,v)∈closedBall y a → partialDeriv 0 f y/512≤partialDeriv 0 f (microscopicEuclidean (0,v))∧
      partialDeriv 0 f (microscopicEuclidean (0,v))≤512*partialDeriv 0 f y):=by
    simpa only [show 2*h*b/2=a by dsimp [a];ring] using K.2
  have Hval:=Hanchor S T north c hS hT hrx ⟨hc,hc'⟩ s ⟨by linarith [hs'.1],hs'.2⟩
  have hAnchor:f (microscopicEuclidean (a,s))=
      S.U (nativeOpenAxisChart S north c (microscopicEuclidean (s,a)))*
        S.V (nativeOpenAxisChart S north c (microscopicEuclidean (s,a))) := by
    change S.U (nativeOpenAxisChart S north c (axisNormalSwap (microscopicEuclidean (a,s))))*
      S.V (nativeOpenAxisChart S north c (axisNormalSwap (microscopicEuclidean (a,s))))=_
    rw [axisNormalSwap_apply]
    rfl
  have Hval':Real.exp (-L)≤f (microscopicEuclidean (a,s))/Real.exp m∧
      f (microscopicEuclidean (a,s))/Real.exp m≤Real.exp L:=by
    rw [hAnchor]
    exact Hval.2
  have hAnchorBall:microscopicEuclidean (a,s)∈closedBall y a:=by
    have E:microscopicEuclidean (a,s)-y=microscopicEuclidean (a,0):=by
      ext i;fin_cases i<;>simp [y,microscopicEuclidean,PiLp.sub_apply]
    rw [mem_closedBall,dist_eq_norm,E]
    simpa [abs_of_pos ha] using microscopicEuclidean_norm_le ((a,0):OrbitPlane)
  let D₀:=partialDeriv 0 f y/Real.exp m
  have hKN(x v:ℝ)(hx:0<x)(hz:microscopicEuclidean (x,v)∈closedBall y a):
      x*D₀/512≤f (microscopicEuclidean (x,v))/Real.exp m∧
      f (microscopicEuclidean (x,v))/Real.exp m≤512*x*D₀:=by
    obtain ⟨L1,L2⟩:=K1 x v hx hz
    constructor
    · convert div_le_div_of_nonneg_right L1 he.le using 1;dsimp [D₀];ring
    · convert div_le_div_of_nonneg_right L2 he.le using 1;dsimp [D₀];ring
  obtain ⟨Ha1,Ha2⟩:=hKN a s ha hAnchorBall
  have hDmin:Real.exp (-L)/(512*a)≤D₀:=by
    apply (div_le_iff₀ (by positivity:0<512*a)).mpr
    nlinarith only [Hval'.1,Ha2]
  have hDmax:D₀≤512*Real.exp L/a:=by
    apply (le_div_iff₀ ha).mpr
    nlinarith only [Hval'.2,Ha1]
  have hpos(x v:ℝ)(hx:0<x)(hz:microscopicEuclidean (x,v)∈closedBall y a):
      m₀*x≤f (microscopicEuclidean (x,v))/Real.exp m∧
      f (microscopicEuclidean (x,v))/Real.exp m≤C*x:=by
    obtain ⟨Hlow,Hhigh⟩:=hKN x v hx hz
    constructor
    · calc
        _=x*(Real.exp (-L)/(512*a))/512:=by dsimp [m₀];ring
        _≤x*D₀/512:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDmin hx.le) (by norm_num)
        _≤_:=Hlow
    · calc
        _≤512*x*D₀:=Hhigh
        _≤512*x*(512*Real.exp L/a):=mul_le_mul_of_nonneg_left hDmax (by positivity)
        _=C*x:=by dsimp [C];ring
  refine ⟨edgeNormal_absComp m s a C ha ha1 (by dsimp [C];positivity)
    (nativeOpenAxisNormalDensity_odd S north c)
    (fun x v hx hz=>⟨(by dsimp [m₀];positivity : 0≤m₀*x).trans (hpos x v hx hz).1,
      (hpos x v hx hz).2⟩),hpos,?_⟩
  intro v hv
  obtain ⟨Klow,Khigh⟩:=K2 v hv
  have Klow':D₀/512≤partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m:=by
    convert div_le_div_of_nonneg_right Klow he.le using 1;dsimp [D₀];ring
  have Khigh':partialDeriv 0 f (microscopicEuclidean (0,v))/Real.exp m≤512*D₀:=by
    convert div_le_div_of_nonneg_right Khigh he.le using 1;dsimp [D₀];ring
  exact ⟨(div_le_div_of_nonneg_right hDmin (by norm_num)).trans Klow',
    Khigh'.trans (mul_le_mul_of_nonneg_left hDmax (by norm_num))⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
