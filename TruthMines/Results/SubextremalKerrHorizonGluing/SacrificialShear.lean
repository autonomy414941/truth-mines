module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialAngular

/-!
# Positive shear along every generator of the small Kerr tail

The two chart-local pulses have a nonzero tangential variation at
their centers, even though their value there is the reference metric.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

theorem sacAngular_shearAtCenter (c : Bool) (ε : ℝ) (i : Fin 2) {z : Vec4}
    (hz : normSq2 (angle z)<4) (ht : z 1=(pack.W i).center)
    (hρ : (pack.W i).rho c ε z=0) (hV : (pack.W i).rhoV c ε z≠0)
    (hf : c=(pack.W i).source ∨ 1/16<normSq2 (angle z)) :
    0<shearCoefficient (sacAngular pack b c ε 0) (sacAngular pack b c ε 1)
      (sacAngular pack b c ε 2) z := by
  let W:=pack.W i
  let l:=fun w=>sacRaw pack b c ε w 0
  let m:=fun w=>sacRaw pack b c ε w 1
  let n:=fun w=>sacRaw pack b c ε w 2
  change W.rho c ε z=0 at hρ
  change W.rhoV c ε z≠0 at hV
  let α:=roundAreaWeight2 (angle z)*W.rhoV c ε z
  let X:=frameX W.source c W.pol (angle z)
  let Y:=frameY W.source c W.pol (angle z)
  have htime : Continuous (fun w:Vec4=>|w 1-W.center|) :=
    (((coordCLM4 1).continuous).sub continuous_const).abs
  have hclose : |z 1-W.center|<(1/4:ℝ) := by simp [W,ht]
  have hov : pack.shape c ε=ᶠ[𝓝 z] W.shape c ε := by
    filter_upwards [(isOpen_lt htime continuous_const).mem_nhds hclose] with w hw
    exact pack.shape_window c ε i (le_of_lt hw)
  have hval : sacRaw pack b c ε z=fun j=>referenceComponent b j (angle z) := by
    rw [sacRaw,hov.eq_of_nhds,SphereWindow.shape,hρ,windowShape_zero]
    abel
  obtain ⟨h₀,h₁,h₂⟩ := W.shape_PD c ε z hz
  have h₀' : PD 1 z (fun w=>W.shape c ε w 0) (α*X) := h₀.value (by simp [α,X,hρ] <;> ring)
  have h₁' : PD 1 z (fun w=>W.shape c ε w 1) (α*Y) := h₁.value (by simp [α,Y,hρ] <;> ring)
  have h₂' : PD 1 z (fun w=>W.shape c ε w 2) (-(α*X)) := h₂.value (by simp [α,X,hρ] <;> ring)
  have hQ := angular_PD contDiff_roundAreaWeight2 z
  have hR (j : Fin 3) := angular_PD (referenceComponent_smooth b j) z
  have hPD₀ : PD 1 z l (α*X) := by
    have h := (((hR 0).add h₀').sub hQ).value (by ring : 0+α*X-0=α*X)
    apply h.congr
    filter_upwards [hov] with w hw
    simp [l,sacRaw,hw,roundMetric]
  have hPD₁ : PD 1 z m (α*Y) := by
    have h := (hR 1).add h₁' |>.value (by ring : 0+α*Y=α*Y)
    apply h.congr
    filter_upwards [hov] with w hw
    simp [m,sacRaw,hw,roundMetric]
  have hPD₂ : PD 1 z n (-(α*X)) := by
    have h := (((hR 2).add h₂').sub hQ).value (by ring : 0+ -(α*X)-0=-(α*X))
    apply h.congr
    filter_upwards [hov] with w hw
    simp [n,sacRaw,hw,roundMetric]
  have hα : α≠0 := mul_ne_zero (roundAreaWeight2_pos _).ne' hV
  have hu : X^2+Y^2=1 := frame_unit _ _ _ hf
  have hnz : α*X≠0 ∨ α*Y≠0 ∨ -(α*X)≠0 := by
    by_contra! hh
    have hx : X=0 := (mul_eq_zero.mp hh.1).resolve_left hα
    have hy : Y=0 := (mul_eq_zero.mp hh.2.1).resolve_left hα
    simp [hx,hy] at hu
  have hdet : l z*n z-(m z)^2=referenceDet b z := by
    change angularDet (sacRaw pack b c ε z)=_
    rw [hval]
    exact unitKerrHor_det_eq b (angle z)
  have hpD : 0<referenceDet b z := unitKerrHorDet_pos b (angle z)
  have hdp : 0<l z*n z-(m z)^2 := hdet.symm ▸ hpD
  have hlp : 0<l z := by
    change 0<sacRaw pack b c ε z 0
    rw [hval]
    exact unitKerrHorG22_pos b (angle z)
  have hnp : 0<n z := by
    have hln : 0<l z*n z := by linarith [sq_nonneg (m z)]
    exact pos_of_mul_pos_right hln hlp.le
  have hd : PD 1 z (referenceDet b) 0 := by
    have hh : ContDiff ℝ smoothOrder (unitKerrHorDet b) := by
      obtain ⟨h₁,h₂,h₃⟩ := contDiff_unitKerrHorG b
      rw [show unitKerrHorDet b=fun p=>unitKerrHorG22 b p*unitKerrHorG33 b p-(unitKerrHorG23 b p)^2
        from funext fun p=>(unitKerrHor_det_eq b p).symm]
      exact (h₁.mul h₃).sub (h₂.pow 2)
    exact angular_PD hh z
  have hnon := normalizingDerivative_nonzero hPD₀ hPD₁ hPD₂ hd hdp hdet.symm
    (add_pos hlp hnp) (by ring) hnz
  let A:=sacAngular pack b c ε
  have hnorm (j : Fin 3) : A j z=referenceComponent b j (angle z) := by
    unfold A sacAngular
    rw [hval]
    have h' := unitKerrHor_det_eq b (angle z)
    change unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-(unitKerrHorG23 b (angle z))^2=
      referenceDet b z at h'
    rw [← h']
    change normalizeAngular (unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-
      (unitKerrHorG23 b (angle z))^2) (unitKerrHorG22 b (angle z))
      (unitKerrHorG23 b (angle z)) (unitKerrHorG33 b (angle z)) j=_
    rw [normalizeAngular_self (h'.symm ▸ hpD)]
    fin_cases j <;> rfl
  have hA₀ : 0<A 0 z := (hnorm 0).symm ▸ unitKerrHorG22_pos b (angle z)
  have hAD : 0<A 0 z*A 2 z-(A 1 z)^2 := by
    rw [hnorm,hnorm,hnorm]
    exact (unitKerrHor_det_eq b (angle z)).symm ▸ hpD
  have hraw : DifferentiableAt ℝ (fun w=>l w*n w-(m w)^2) z :=
    (hPD₀.diff.fun_mul hPD₂.diff).sub (hPD₁.diff.pow 2)
  have hrawp : ∀ᶠ w in 𝓝 z,0<l w*n w-(m w)^2 :=
    hraw.continuousAt.eventually (lt_mem_nhds hdp)
  have hDp : ∀ᶠ w in 𝓝 z,0<referenceDet b w :=
    Eventually.of_forall fun _=>unitKerrHorDet_pos b _
  have hfactor : DifferentiableAt ℝ
      (fun w=>conformalFactor (referenceDet b w) (l w) (m w) (n w)) z := by
    have hdiv : DifferentiableAt ℝ (fun w=>referenceDet b w/(l w*n w-(m w)^2)) z := diffAt_div4 hd.diff hraw hdp.ne'
    exact hdiv.sqrt (div_pos hpD hdp).ne'
  have hAd (j : Fin 3) : DifferentiableAt ℝ (A j) z := by
    fin_cases j
    · exact hfactor.fun_mul hPD₀.diff
    · exact hfactor.fun_mul hPD₁.diff
    · exact hfactor.fun_mul hPD₂.diff
  have hE : (fun w=>A 0 w*A 2 w-A 1 w*A 1 w)=ᶠ[𝓝 z] referenceDet b := by
    filter_upwards [hrawp,hDp] with w hw hw'
    simpa [A,sacAngular,pow_two] using normalizeAngular_det hw' hw
  have hdt := pderiv4_eq_of_eventuallyEq hE 1
  rw [hd.eq,pderiv4_sub ((hAd 0).fun_mul (hAd 2)) ((hAd 1).fun_mul (hAd 1)),
    pderiv4_mul (hAd 0) (hAd 2),pderiv4_mul (hAd 1) (hAd 1)] at hdt
  have htr : A 2 z*pderiv4 1 (A 0) z+A 0 z*pderiv4 1 (A 2) z-
      2*A 1 z*pderiv4 1 (A 1) z=0 := by linear_combination hdt
  exact mul_pos (by norm_num) (tracefree_shear_pos hA₀ hAD htr hnon)

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
