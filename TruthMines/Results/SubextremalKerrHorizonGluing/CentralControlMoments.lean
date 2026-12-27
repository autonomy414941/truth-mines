module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralMomentCovariance

/-!
# Single and quadrature moment formulas for actual control windows

The gradient remainder is the differential of the intrinsic
scalar budget. The remaining force is the derivative-gaining
linear solve for single windows and the exact bilinear correction
for two-quadrature windows.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

theorem native_single {a : X→ℝ} {C : Bool→Data X} (x : X) (j : Fin n) (p : Pt2)
    {U : Set Vec4}
    (hB : (pack.centralBase a C (pack.W j).source x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C (pack.W j).source x).logD 1 w=
      pack.expense (pack.W j).source x w)
    (hz : ∀ t∈uIcc (-(1/4):ℝ) (1/4),windowPoint (pack.W j).center t p∈U)
    (hzero : (pack.W j).quadrature (pack.W j).source x=ᶠ[𝓝 p] (fun _=>0)) :
    let W := pack.W j
    let b := W.source
    let A := W.amplitude b x
    let o := W.center
    pack.windowMoment a C b x j 2 p=
      gain W.f o*(W.pol.x*weightedX A p+W.pol.y*weightedY A p)+pderivX (W.potentialAt b x) p ∧
    pack.windowMoment a C b x j 3 p=
      gain W.f o*(W.pol.y*weightedX A p-W.pol.x*weightedY A p)+pderivY (W.potentialAt b x) p := by
  dsimp only
  let W := pack.W j
  let b := W.source
  let A := W.amplitude b x
  let B := W.quadrature b x
  let o := W.center
  have h₀ : B p=0 := hzero.eq_of_nhds
  have hx : pderivX B p=0 := by
    unfold pderivX B
    rw [hzero.fderiv_eq (𝕜:=ℝ),fderiv_const_apply]
    rfl
  have hy : pderivY B p=0 := by
    unfold pderivY B
    rw [hzero.fderiv_eq (𝕜:=ℝ),fderiv_const_apply]
    rfl
  have hp : W.potentialAt b x=ᶠ[𝓝 p] scalarFlux W.f o A := by
    filter_upwards [hzero] with q hq
    have hz : W.quadrature b x q=0 := hq
    simp [SphereWindow.potentialAt,scalarFlux,A,o,hz]
  obtain ⟨hmx,hmy⟩ := pack.native_moment x j p hB hlog hz
  change pack.windowMoment a C b x j 2 p=Real.exp o*(Waveform.flux
      (Waveform.mix W.f W.g (A p) (B p)) (Waveform.mix W.f W.g (pderivX A p) (pderivX B p))+
      W.pol.x/2*((Waveform.mix W.f W.g (pderivX A p) (pderivX B p)).L (-1)+
        pderivX roundAreaWeight2 p/roundAreaWeight2 p*(Waveform.mix W.f W.g (A p) (B p)).L (-1))+
      W.pol.y/2*((Waveform.mix W.f W.g (pderivY A p) (pderivY B p)).L (-1)+
        pderivY roundAreaWeight2 p/roundAreaWeight2 p*(Waveform.mix W.f W.g (A p) (B p)).L (-1))) at hmx
  change pack.windowMoment a C b x j 3 p=Real.exp o*(Waveform.flux
      (Waveform.mix W.f W.g (A p) (B p)) (Waveform.mix W.f W.g (pderivY A p) (pderivY B p))+
      W.pol.y/2*((Waveform.mix W.f W.g (pderivX A p) (pderivX B p)).L (-1)+
        pderivX roundAreaWeight2 p/roundAreaWeight2 p*(Waveform.mix W.f W.g (A p) (B p)).L (-1))+
      (-W.pol.x)/2*((Waveform.mix W.f W.g (pderivY A p) (pderivY B p)).L (-1)+
        pderivY roundAreaWeight2 p/roundAreaWeight2 p*(Waveform.mix W.f W.g (A p) (B p)).L (-1))) at hmy
  simp only [h₀,hx,hy,Waveform.mix_zero_right,Waveform.L_scale,Waveform.flux_scalars] at hmx hmy
  have hx' : pderivX (W.potentialAt b x) p=pderivX (scalarFlux W.f o A) p := by
    unfold pderivX; rw [hp.fderiv_eq]
  have hy' : pderivY (W.potentialAt b x) p=pderivY (scalarFlux W.f o A) p := by
    unfold pderivY; rw [hp.fderiv_eq]
  change pack.windowMoment a C b x j 2 p=_ ∧ pack.windowMoment a C b x j 3 p=_
  constructor
  · rw [hmx,hx',scalarFlux_x (W.amplitude_C2 b x)]
    unfold gain weightedX weightedY
    ring
  · rw [hmy,hy',scalarFlux_y (W.amplitude_C2 b x)]
    unfold gain weightedX weightedY
    ring

theorem native_quad {a : X→ℝ} {C : Bool→Data X} (x : X) (j : Fin n) (p : Pt2)
    {U : Set Vec4}
    (hB : (pack.centralBase a C (pack.W j).source x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C (pack.W j).source x).logD 1 w=
      pack.expense (pack.W j).source x w)
    (hz : ∀ t∈uIcc (-(1/4):ℝ) (1/4),windowPoint (pack.W j).center t p∈U)
    (hf : (pack.W j).f=Waveform.loop) (hg : (pack.W j).g=Waveform.loop.diff) :
    let W := pack.W j
    let b := W.source
    let A := W.amplitude b x
    let B := W.quadrature b x
    let o := W.center
    pack.windowMoment a C b x j 2 p= -quadGain o*B p*pderivX A p+pderivX (W.potentialAt b x) p ∧
    pack.windowMoment a C b x j 3 p= -quadGain o*B p*pderivY A p+pderivY (W.potentialAt b x) p := by
  dsimp only
  let W := pack.W j
  let b := W.source
  let A := W.amplitude b x
  let B := W.quadrature b x
  let o := W.center
  have hp : W.potentialAt b x=quadPotential o A B := by
    funext q; simp [SphereWindow.potentialAt,quadPotential,scalarFlux,W,b,A,B,o,hf,hg]
  obtain ⟨hmx,hmy⟩ := pack.native_moment x j p hB hlog hz
  rw [hf,hg] at hmx hmy
  rw [Waveform.quadrature_flux] at hmx hmy
  simp only [Waveform.mix,Waveform.L_add,Waveform.L_scale,Waveform.loop_zero,loop_diff_zero,mul_zero,zero_add,add_zero] at hmx hmy
  change pack.windowMoment a C b x j 2 p=_ ∧ pack.windowMoment a C b x j 3 p=_
  constructor
  · rw [hmx,hp,quadPotential_x (W.amplitude_C2 b x) (W.quadrature_C2 b x)]
    unfold quadGain
    ring
  · rw [hmy,hp,quadPotential_y (W.amplitude_C2 b x) (W.quadrature_C2 b x)]
    unfold quadGain
    ring

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
