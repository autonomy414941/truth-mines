module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowPack

/-!
# Exact quadratic shear energy of the global window pack

Angular frame coefficients do not depend on the generator parameter.
At an active window the true angular logarithmic derivative is the
fixed trace-free matrix times the pulse derivative. Outside the
windows it vanishes. Consequently the full geometric shear energy
of the normalized shape is exactly eight times the extra lapse rate.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff BigOperators

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

lemma angular_PD {a : Pt2→ℝ} (ha : ContDiff ℝ smoothOrder a) (z : Vec4) :
    PD 1 z (fun w=>a (angle w)) 0 := by
  have h : DifferentiableAt ℝ (fun w=>a (angle w)) z :=
    ((ha.comp angle_smooth).differentiable (by simp [smoothOrder])) z
  refine ⟨h,pderiv4_eq_zero_of_indep h ?_⟩
  intro t
  simp [angle,basisVec4_apply]

namespace SphereWindow

variable (W : SphereWindow X s)

lemma rho_PD (c : Bool) (x : X) (z : Vec4) (hz : normSq2 (angle z)<4) :
    PD 1 z (W.rho c x) (W.rhoV c x z) :=
  ⟨(W.rho_angular_regular c x z hz).differentiableAt (by norm_num),W.rho_time c x z hz⟩

lemma shape_PD (c : Bool) (x : X) (z : Vec4) (hz : normSq2 (angle z)<4) :
    PD 1 z (fun w=>W.shape c x w 0)
      (roundAreaWeight2 (angle z)*W.rhoV c x z*
        (Real.sinh (W.rho c x z)+frameX W.source c W.pol (angle z)*Real.cosh (W.rho c x z))) ∧
    PD 1 z (fun w=>W.shape c x w 1)
      (roundAreaWeight2 (angle z)*W.rhoV c x z*
        frameY W.source c W.pol (angle z)*Real.cosh (W.rho c x z)) ∧
    PD 1 z (fun w=>W.shape c x w 2)
      (roundAreaWeight2 (angle z)*W.rhoV c x z*
        (Real.sinh (W.rho c x z)-frameX W.source c W.pol (angle z)*Real.cosh (W.rho c x z))) := by
  have h := W.rho_PD c x z hz
  have hQ := angular_PD contDiff_roundAreaWeight2 z
  have hX := angular_PD (frameX_smooth W.source c W.pol) z
  have hY := angular_PD (frameY_smooth W.source c W.pol) z
  change PD 1 z (fun w=>roundAreaWeight2 (angle w)*(Real.cosh (W.rho c x w)+
    frameX W.source c W.pol (angle w)*Real.sinh (W.rho c x w))) _ ∧
    PD 1 z (fun w=>roundAreaWeight2 (angle w)*(frameY W.source c W.pol (angle w)*
      Real.sinh (W.rho c x w))) _ ∧
    PD 1 z (fun w=>roundAreaWeight2 (angle w)*(Real.cosh (W.rho c x w)-
      frameX W.source c W.pol (angle w)*Real.sinh (W.rho c x w))) _
  exact ⟨(hQ.mul (h.cosh.add (hX.mul h.sinh))).value (by ring),
    (hQ.mul (hY.mul h.sinh)).value (by ring),
    (hQ.mul (h.cosh.sub (hX.mul h.sinh))).value (by ring)⟩

theorem shape_energy (c : Bool) (x : X) (z : Vec4) (hz : normSq2 (angle z)<4) :
    sphereMetricVShearSq4 (fun w=>W.shape c x w 0) (fun w=>W.shape c x w 1)
      (fun w=>W.shape c x w 2) z=2*(W.rhoV c x z)^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := W.shape_PD c x z hz
  have hd := W.shape_det c x z
  have hQ : 0<roundAreaWeight2 (angle z) := roundAreaWeight2_pos _
  by_cases h : c=W.source ∨ 1/16<normSq2 (angle z)
  · have hu := frame_unit W.source c W.pol h
    let E' : Polarization :=
      ⟨frameX W.source c W.pol (angle z),frameY W.source c W.pol (angle z),hu⟩
    let A := E'.shear (fun _=>1) (fun _=>roundAreaWeight2 (angle z)) (W.rho c x)
    have hA := E'.logarithmic (fun _=>1) hQ.ne'
      (PD.const (roundAreaWeight2 (angle z)) |>.value (by ring : (0:ℝ)=roundAreaWeight2 (angle z)*0))
      (W.rho_PD c x z hz)
    have hE := A.energy z
    have hinner := hA.inner hA
    rw [hinner] at hE
    have hval : A.l z=W.shape c x z 0 ∧ A.m z=W.shape c x z 1 ∧ A.n z=W.shape c x z 2 := by
      exact ⟨rfl,rfl,rfl⟩
    obtain ⟨a,b,d⟩ := hval
    have hρ := W.rho_PD c x z hz
    have hfl := ((PD.const (roundAreaWeight2 (angle z))).mul (hρ.cosh.add (hρ.sinh.scale E'.x))).eq
    have hfm := ((PD.const (roundAreaWeight2 (angle z))).mul (hρ.sinh.scale E'.y)).eq
    have hfn := ((PD.const (roundAreaWeight2 (angle z))).mul (hρ.cosh.sub (hρ.sinh.scale E'.x))).eq
    have e₀ : pderiv4 1 A.l z=pderiv4 1 (fun w=>W.shape c x w 0) z := by
      change pderiv4 1 (fun w=>roundAreaWeight2 (angle z)*(Real.cosh (W.rho c x w)+E'.x*Real.sinh (W.rho c x w))) z=_
      rw [hfl,h₀.eq]
      dsimp [E']; ring
    have e₁ : pderiv4 1 A.m z=pderiv4 1 (fun w=>W.shape c x w 1) z := by
      change pderiv4 1 (fun w=>roundAreaWeight2 (angle z)*(E'.y*Real.sinh (W.rho c x w))) z=_
      rw [hfm,h₁.eq]
      dsimp [E']; ring
    have e₂ : pderiv4 1 A.n z=pderiv4 1 (fun w=>W.shape c x w 2) z := by
      change pderiv4 1 (fun w=>roundAreaWeight2 (angle z)*(Real.cosh (W.rho c x w)-E'.x*Real.sinh (W.rho c x w))) z=_
      rw [hfn,h₂.eq]
      dsimp [E']; ring
    unfold sphereMetricVShearSq4 at hE ⊢
    rw [a,b,d,e₀,e₁,e₂] at hE
    linear_combination hE
  · have hc : c= !W.source := by
      have hne : c≠W.source := fun h' => h (Or.inl h')
      cases hW : W.source <;> cases c <;> simp_all
    have hr : normSq2 (angle z)<1/4 := by
      have hh : ¬1/16<normSq2 (angle z) := fun h' => h (Or.inr h')
      linarith
    have hv : W.rhoV c x z=0 := hc ▸ W.rhoV_other_zero x hr
    unfold sphereMetricVShearSq4
    rw [h₀.eq,h₁.eq,h₂.eq,hv]
    ring

end SphereWindow

lemma shear_energy_congr {F G : Vec4→Fin 3→ℝ} {z : Vec4}
    (h : F=ᶠ[𝓝 z] G) :
    sphereMetricVShearSq4 (fun w=>F w 0) (fun w=>F w 1) (fun w=>F w 2) z=
      sphereMetricVShearSq4 (fun w=>G w 0) (fun w=>G w 1) (fun w=>G w 2) z := by
  have h₀ : (fun w=>F w 0)=ᶠ[𝓝 z] (fun w=>G w 0) := h.mono fun _ h=>congrFun h 0
  have h₁ : (fun w=>F w 1)=ᶠ[𝓝 z] (fun w=>G w 1) := h.mono fun _ h=>congrFun h 1
  have h₂ : (fun w=>F w 2)=ᶠ[𝓝 z] (fun w=>G w 2) := h.mono fun _ h=>congrFun h 2
  simp only [sphereMetricVShearSq4,pderiv4_eq_of_eventuallyEq h₀,pderiv4_eq_of_eventuallyEq h₁,
    pderiv4_eq_of_eventuallyEq h₂,h₀.eq_of_nhds,h₁.eq_of_nhds,h₂.eq_of_nhds]

namespace WindowPack

variable {n : ℕ} (pack : WindowPack X s n)

theorem shape_energy (c : Bool) (x : X) (z : Vec4) (hz : normSq2 (angle z)<4) :
    sphereMetricVShearSq4 (fun w=>pack.shape c x w 0) (fun w=>pack.shape c x w 1)
      (fun w=>pack.shape c x w 2) z=8*(pack.expense c x z-1/4) := by
  classical
  by_cases h : ∃ i,|z 1-(pack.W i).center|<1/4
  · obtain ⟨i,hi⟩ := h
    have hc : Continuous (fun w : Vec4=>|w 1-(pack.W i).center|) := (((coordCLM4 1).continuous).sub continuous_const).abs
    have he : pack.shape c x=ᶠ[𝓝 z] (pack.W i).shape c x := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hi] with w hw
      exact pack.shape_window c x i (le_of_lt hw)
    rw [shear_energy_congr he,(pack.W i).shape_energy c x z hz,pack.expense_window c x i hi.le]
    ring
  · have ht (i : Fin n) : 1/16 < |z 1-(pack.W i).center| := by
      have hh : ¬ |z 1-(pack.W i).center|<1/4 := fun hi=>h ⟨i,hi⟩
      exact lt_of_lt_of_le (by norm_num : (1/16:ℝ)<1/4) (le_of_not_gt hh)
    have ho (i : Fin n) : ∀ᶠ w in 𝓝 z,1/16 < |w 1-(pack.W i).center| := by
      have hc : Continuous (fun w : Vec4=>|w 1-(pack.W i).center|) :=
        (((coordCLM4 1).continuous).sub continuous_const).abs
      exact (isOpen_lt continuous_const hc).mem_nhds (ht i)
    have he : pack.shape c x=ᶠ[𝓝 z] (fun w=>roundMetric (angle w)) := by
      filter_upwards [eventually_all.mpr ho] with w hw
      exact pack.shape_round c x hw
    rw [shear_energy_congr he,pack.expense_round c x ht]
    have ha := (angular_PD contDiff_roundAreaWeight2 z).eq
    have hb : pderiv4 1 (fun w=>roundMetric (angle w) 1) z=0 := by
      simp [roundMetric,pderiv4_const]
    have h₀ : pderiv4 1 (fun w=>roundMetric (angle w) 0) z=0 := by
      simpa [roundMetric] using ha
    have h₂ : pderiv4 1 (fun w=>roundMetric (angle w) 2) z=0 := by
      simpa [roundMetric] using ha
    unfold sphereMetricVShearSq4
    rw [h₀,hb,h₂]
    simp

theorem determinant_time (c : Bool) (x : X) (z : Vec4)
    (hd : ∀ i,DifferentiableAt ℝ (fun w=>pack.shape c x w i) z) :
    pack.shape c x z 2*pderiv4 1 (fun w=>pack.shape c x w 0) z+
      pack.shape c x z 0*pderiv4 1 (fun w=>pack.shape c x w 2) z-
      2*pack.shape c x z 1*pderiv4 1 (fun w=>pack.shape c x w 1) z=0 := by
  let a := PD.of_diff 1 (hd 0)
  let b := PD.of_diff 1 (hd 1)
  let d := PD.of_diff 1 (hd 2)
  have hh := ((a.mul d).sub (b.mul b)).eq
  have he : (fun w=>pack.shape c x w 0*pack.shape c x w 2-
      pack.shape c x w 1*pack.shape c x w 1)=
      (fun w=>roundAreaWeight2 (angle w)^2) := by
    funext w
    have h := pack.shape_det c x w
    unfold angularDet at h
    rw [pow_two] at h
    exact h
  rw [he,(angular_PD (contDiff_roundAreaWeight2.pow 2) z).eq] at hh
  linarith

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
