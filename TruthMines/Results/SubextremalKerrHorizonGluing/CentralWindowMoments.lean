module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralWindowForce

/-!
# Exact native chart moments in the actual central geometry

Both components of the torsion forcing have the computed pulse
moment with the true geometric lapse. The same result applies
to the single and two-quadrature windows and to the optical-only
reservoir windows.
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

def instantForce (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (i : Fin 4) :=
  Base.intrinsicForce (pack.centralBase a C c x) density i

def windowMoment (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (j : Fin n) (i : Fin 4) (p : Pt2) :=
  ∫ t in (-(1/4):ℝ)..1/4,pack.instantForce a C c x i (windowPoint (pack.W j).center t p)

theorem native_moment {a : X→ℝ} {C : Bool→Data X} (x : X) (j : Fin n) (p : Pt2)
    {U : Set Vec4}
    (hB : (pack.centralBase a C (pack.W j).source x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C (pack.W j).source x).logD 1 w=
      pack.expense (pack.W j).source x w)
    (hz : ∀ t∈uIcc (-(1/4):ℝ) (1/4), windowPoint (pack.W j).center t p∈U) :
    let W := pack.W j
    let b := W.source
    let A := W.amplitude b x
    let B := W.quadrature b x
    let o := W.center
    let F := Waveform.mix W.f W.g (A p) (B p)
    let Fx := Waveform.mix W.f W.g (pderivX A p) (pderivX B p)
    let Fy := Waveform.mix W.f W.g (pderivY A p) (pderivY B p)
    let vx := pderivX roundAreaWeight2 p/roundAreaWeight2 p
    let vy := pderivY roundAreaWeight2 p/roundAreaWeight2 p
    pack.windowMoment a C b x j 2 p=Real.exp o*(Waveform.flux F Fx+
      W.pol.x/2*(Fx.L (-1)+vx*F.L (-1))+W.pol.y/2*(Fy.L (-1)+vy*F.L (-1))) ∧
    pack.windowMoment a C b x j 3 p=Real.exp o*(Waveform.flux F Fy+
      W.pol.y/2*(Fx.L (-1)+vx*F.L (-1))+(-W.pol.x)/2*(Fy.L (-1)+vy*F.L (-1))) := by
  dsimp only
  let W := pack.W j
  let b := W.source
  let A := W.amplitude b x
  let B := W.quadrature b x
  let o := W.center
  let ρ := mixedPulse W.f W.g A B o
  have hρ : ContDiff ℝ 2 ρ := mixedPulse_smooth _ _ (W.amplitude_C2 b x) (W.quadrature_C2 b x) _
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :
      pack.instantForce a C b x 2 (windowPoint o t p)=impulse ρ 2 W.pol.x W.pol.y (windowPoint o t p) ∧
      pack.instantForce a C b x 3 (windowPoint o t p)=impulse ρ 3 W.pol.y (-W.pol.x) (windowPoint o t p) := by
    have h : |(windowPoint o t p) 1-W.center|≤1/4 := by
      rw [uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4)] at ht
      simp only [windowPoint,mkVec4_one,o,add_sub_cancel_left]
      exact abs_le.mpr ht
    obtain ⟨hg,hx,hy⟩ := pack.source_window x j hB hlog (hz t ht) h
    have hr : W.rho b x=ρ := W.rho_mixed b x
    rw [hr] at hg hx hy
    exact ⟨hx.trans (W.pol.gradient_x hρ.contDiffAt hg),hy.trans (W.pol.gradient_y hρ.contDiffAt hg)⟩
  constructor
  · unfold windowMoment
    rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).1)]
    exact impulse_integral_full (W.amplitude_C2 b x) (W.quadrature_C2 b x) _ _ _ _ 2 (Or.inl rfl) _ _
  · unfold windowMoment
    rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).2)]
    simpa using impulse_integral_full (W.amplitude_C2 b x) (W.quadrature_C2 b x) _ _ _ _ 3 (Or.inr rfl) W.pol.y (-W.pol.x)

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
