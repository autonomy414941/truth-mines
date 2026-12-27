module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SecondShiftMoment

/-!
# The second resonance of a pure shear pulse
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {b μ : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F : ℝ → DoubleNullJetData4} {V : DoubleNullJetData4}

lemma secondDrive_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (V : DoubleNullJetData4)
    (hΩ : ∀ z, V.Ω₀ z = 0) (z : Vec4) (i : Fin 3) :
    secondDrive (unitKerrVacJet b hb c) V V i (projH4 z) = linStage5SymRHS b hb c V z i := by
  simp only [secondDrive,dSweep,H,triple_at,dA,linStage5SymRHS,linStage2Mat4,
    angularR,dAngular,projH4_idem,hΩ,mul_zero,zero_mul,sub_zero]
  rfl

def cascade (b : ℝ) (hb : |b| < 1) (c : Bool) (V : DoubleNullJetData4) :=
  linStage4Step b hb c (linStage3Step b hb c
    (linStage2Step b hb c (linStage1Step (-2*unitKerrKappa b) b hb c V)))

/-- The intermediate first shear and lapse have no boundary contributions. -/
structure Quiet (κ : ℝ) (o : Vec4) (F : ℝ → DoubleNullJetData4) : Prop where
  k : ∀ i, Closed κ o (fun x => K (F x) i)
  w : Closed κ o (fun x => (F x).w1)

theorem Anchored.second_terminal
    (a : Anchored (unitKerrKappa b) (-2*unitKerrKappa b) o F (unitKerrVacJet b hb c) V)
    (hΩ : ∀ z, V.Ω₀ z = 0) (hc : Quiet (unitKerrKappa b) o F) (i : Fin 3) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      variation (fun x => H (F x) i) (boost (unitKerrKappa b) (1/4) z) -
      variation (fun x => H (F x) i) (boost (unitKerrKappa b) (-(1/4)) z) =
        linStage5SymRHS b hb c (cascade b hb c V) z i := by
  have h₂ := a.second hc.k
  have h₃ := a.third h₂ hc.w
  have h₄ := a.fourth h₃ hΩ
  have he : 2 * unitKerrKappa b + -2*unitKerrKappa b = 0 := by ring
  filter_upwards [a.measure_h h₄ i,(a.shear i).reg.near] with z hz hr h₀
  specialize hz h₀
  rw [he] at hz
  have hd : ∀ z, (cascade b hb c V).Ω₀ z = 0 := hΩ
  rw [terminal (n := 2) hr h₀,add_sub_cancel_left,hz,
    ← secondDrive_eq b hb c _ hd,projH4_eq_self h₀]
  rfl

theorem second_pointwise {p : Pt2} {x y w : Pt2 → ℝ}
    (a : Anchored (unitKerrKappa b) (-2*unitKerrKappa b) (slicePt4 p) F
      (unitKerrVacJet b hb c) (pSubInitJet b x y w))
    (hc : Quiet (unitKerrKappa b) (slicePt4 p) F) (i : Fin 3) :
    variation (fun r => H (F r) i) (boost (unitKerrKappa b) (1/4) (slicePt4 p)) -
    variation (fun r => H (F r) i) (boost (unitKerrKappa b) (-(1/4)) (slicePt4 p)) =
      kerrF5Pointwise b hb c x y w i p :=
  (a.second_terminal (fun _ => rfl) hc i).self_of_nhds (slicePt4_zero p)


end TruthMines.SubextremalKerrHorizonGluing.Pulse
