module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PlaneStretch

/-!
# The divergence of a shear on the exponential area interval
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


namespace Polarization

variable {E : Polarization} {Ω ρ : Vec4 → ℝ} {z : Vec4}

def lateral (ρ : Vec4 → ℝ) (i : Fin 4) (z : Vec4) :=
  pderiv4 i (pderiv4 1 ρ) z + volumeD i z * pderiv4 1 ρ z

lemma columns_on_window (E : Polarization) (Ω : Vec4 → ℝ) (hρ : ContDiffAt ℝ 2 ρ z) :
    let A := E.window Ω ρ
    (A.xx 1 =ᶠ[𝓝 z] fun u => (1 + E.x * pderiv4 1 ρ u) / 2) ∧
    (A.xy 1 =ᶠ[𝓝 z] fun u => E.y * pderiv4 1 ρ u / 2) ∧
    (A.yx 1 =ᶠ[𝓝 z] fun u => E.y * pderiv4 1 ρ u / 2) ∧
    (A.yy 1 =ᶠ[𝓝 z] fun u => (1 - E.x * pderiv4 1 ρ u) / 2) ∧
    (A.tr 1 =ᶠ[𝓝 z] fun _ => 1) := by
  have hc := hρ.eventually (by decide)
  have he := hc.mono fun _ hu => E.expansion Ω (hu.differentiableAt (by decide))
  exact ⟨he.mono fun _ hu => hu.xx,he.mono fun _ hu => hu.xy,he.mono fun _ hu => hu.yx,
    he.mono fun _ hu => hu.yy,he.mono fun _ hu => hu.trace⟩

lemma half {i : Fin 4} {f : Vec4 → ℝ} {d : ℝ}
    (h : PD i z f d) : PD i z (fun u => f u / 2) (d / 2) :=
  (h.div (PD.const 2) (by norm_num)).value (by ring)

lemma divergence_x (E : Polarization) (Ω : Vec4 → ℝ) (hρ : ContDiffAt ℝ 2 ρ z) :
    let A := E.window Ω ρ
    A.div 2 (A.xx 1) (A.yx 1) z =
      (E.x * lateral ρ 2 z + E.y * lateral ρ 3 z - pderiv4 1 ρ z * pderiv4 2 ρ z)/2 := by
  have hs := hρ.differentiableAt (by decide)
  have hv := (contDiffAt_pderiv4 (n := 1) 1 hρ (by decide)).differentiableAt one_ne_zero
  obtain ⟨ha,_,hb,_,_⟩ := E.columns_on_window Ω hρ
  have h₂ := E.angular Ω hs (by decide : (2 : Fin 4) ≠ 1)
  have h₃ := E.angular Ω hs (by decide : (3 : Fin 4) ≠ 1)
  have h₁ := E.expansion Ω hs
  dsimp only [Base.div,lateral]
  rw [pderiv4_eq_of_eventuallyEq ha,pderiv4_eq_of_eventuallyEq hb,
    (half ((PD.const 1).add ((PD.of_diff 2 hv).scale E.x))).eq,
    (half ((PD.of_diff 3 hv).scale E.y)).eq,h₂.trace,h₃.trace,h₁.xx,h₁.yx,h₂.inner h₁]
  ring

lemma divergence_y (E : Polarization) (Ω : Vec4 → ℝ) (hρ : ContDiffAt ℝ 2 ρ z) :
    let A := E.window Ω ρ
    A.div 3 (A.xy 1) (A.yy 1) z =
      (E.y * lateral ρ 2 z - E.x * lateral ρ 3 z - pderiv4 1 ρ z * pderiv4 3 ρ z)/2 := by
  have hs := hρ.differentiableAt (by decide)
  have hv := (contDiffAt_pderiv4 (n := 1) 1 hρ (by decide)).differentiableAt one_ne_zero
  obtain ⟨_,ha,_,hb,_⟩ := E.columns_on_window Ω hρ
  have h₂ := E.angular Ω hs (by decide : (2 : Fin 4) ≠ 1)
  have h₃ := E.angular Ω hs (by decide : (3 : Fin 4) ≠ 1)
  have h₁ := E.expansion Ω hs
  dsimp only [Base.div,lateral]
  rw [pderiv4_eq_of_eventuallyEq ha,pderiv4_eq_of_eventuallyEq hb,
    (half ((PD.of_diff 2 hv).scale E.y)).eq,
    (half ((PD.const 1).sub ((PD.of_diff 3 hv).scale E.x))).eq,
    h₂.trace,h₃.trace,h₁.xy,h₁.yy,h₃.inner h₁]
  ring

end Polarization

end TruthMines.SubextremalKerrHorizonGluing.Optics
