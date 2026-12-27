module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralForceIntegral

/-!
# Covariant moments of the central controls
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

/-! ## Covariance and regularity of the integrated moments -/

section CentralMomentCovariance

namespace WindowPack

variable (pack : WindowPack X s n)

lemma windowPoint_cont (o : ℝ) (p : Pt2) : Continuous (fun t=>windowPoint o t p) :=
  (timePoint_cont p).comp (continuous_const.add continuous_id)

lemma windowPoint_mem {lo hi o : ℝ} {p : Pt2} (hp : normSq2 p<4)
    (hl : lo<o-1/4) (hr : o+1/4<hi)
    {t : ℝ} (ht : t∈uIcc (-(1/4):ℝ) (1/4)) : windowPoint o t p∈cylH4 lo hi := by
  rw [uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4)] at ht
  exact ⟨by simp only [windowPoint,mkVec4_one,mem_Ioo]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩,
    by simpa [windowPoint,normSq2] using hp⟩

lemma moment_integrable {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (h : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (ht : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (i : Fin 4) (j : Fin n) {p : Pt2} (hp : normSq2 p<4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    IntervalIntegrable (fun t=>pack.instantForce a C c x i (windowPoint (pack.W j).center t p)) volume (-(1/4):ℝ) (1/4) := by
  have hD : Continuous density := Real.continuous_exp.comp (coordCLM4 1).continuous
  exact ((h.force_continuous ht (fun z _=>pack.metricField_pos c x z) i hD.continuousOn).comp
    (windowPoint_cont _ _).continuousOn (fun _ h=>windowPoint_mem hp hl hr h)).intervalIntegrable

theorem moment_stereo {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (ha : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hb : (pack.centralBase a C (!c) x).Chart (cylH4 lo hi))
    (hta : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (htb : ∀ z∈cylH4 lo hi,(pack.centralBase a C (!c) x).tr 1 z=1)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p)
    (j : Fin n) {p : Pt2} (hp : normSq2 p<4) (hq : 1/4<normSq2 p)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.windowMoment a C c x j 2 p=
      stereoJac2D11 p*pack.windowMoment a C (!c) x j 2 (stereoTransition2 p)+
      stereoJac2D12 p*pack.windowMoment a C (!c) x j 3 (stereoTransition2 p) ∧
    pack.windowMoment a C c x j 3 p=
      stereoJac2D12 p*pack.windowMoment a C (!c) x j 2 (stereoTransition2 p)-
      stereoJac2D11 p*pack.windowMoment a C (!c) x j 3 (stereoTransition2 p) := by
  let o := (pack.W j).center
  let q := stereoTransition2 p
  have hq' : normSq2 q<4 := by
    unfold q
    rw [normSq2_stereoTransition2 (by linarith : normSq2 p≠0),div_lt_iff₀ (by linarith : 0<normSq2 p)]
    linarith
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :
      pack.instantForce a C c x 2 (windowPoint o t p)=
        stereoJac2D11 p*pack.instantForce a C (!c) x 2 (windowPoint o t q)+
        stereoJac2D12 p*pack.instantForce a C (!c) x 3 (windowPoint o t q) ∧
      pack.instantForce a C c x 3 (windowPoint o t p)=
        stereoJac2D12 p*pack.instantForce a C (!c) x 2 (windowPoint o t q)-
        stereoJac2D11 p*pack.instantForce a C (!c) x 3 (windowPoint o t q) := by
    have hz : windowPoint o t p∈annulusCylH4 lo hi (1/4) :=
      ⟨windowPoint_mem hp hl hr ht,by simpa [windowPoint,normSq2] using hq⟩
    have hh := pack.force_stereo c x ha hb hta htb hC hz
    have hq'' : stereoTransition4 (windowPoint o t p)=windowPoint o t q := by
      simp [windowPoint,stereoTransition4,stereoTransition2,q,normSq2]
    rw [hq''] at hh
    simpa [windowPoint,angle] using hh
  have ix := pack.moment_integrable (!c) x hb htb 2 j hq' hl hr
  have iy := pack.moment_integrable (!c) x hb htb 3 j hq' hl hr
  unfold windowMoment
  constructor
  · rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).1),
      intervalIntegral.integral_add (ix.const_mul _) (iy.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  · rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).2),
      intervalIntegral.integral_sub (ix.const_mul _) (iy.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end WindowPack

end CentralMomentCovariance

/-!
## Single and quadrature moment formulas for actual control windows

The gradient remainder is the differential of the intrinsic
scalar budget. The remaining force is the derivative-gaining
linear solve for single windows and the exact bilinear correction
for two-quadrature windows.
-/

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
  simp only [Waveform.mix,Waveform.L_add,Waveform.L_scale,Waveform.loop_zero,loop_diff_zero,mul_zero,add_zero] at hmx hmy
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
