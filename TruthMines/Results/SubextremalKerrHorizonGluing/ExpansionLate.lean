module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionEarly

/-!
# The final three transport stages and first transverse derivative
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

namespace Fields
variable (g : Base) (l : Incident) (t : Rates) (inv : Scalar)

def stageThree (c : Scalar) : Incident :=
  let f := g.stage2.tensor l t inv
  let w := (Jet.cut Scalar.half * (f.linRicci transverse generator).project - (0:LJ)) * Jet.cut c
  ⟨l.lapse, l.g22, l.g23, l.g33, l.b12, l.b13, l.k22, l.k23, l.k33, w, 0, 0, 0, 0, 0, 0, 0, 0,
    0⟩

def stageFour : Incident :=
  let f := g.stage3.tensor l t inv
  let a (i : I4) := Jet.cut (4:Scalar) * (g.lapse.project*g.lapse.project) *
    (f.linRicci transverse i).project
  let q2 := a meridian + l.g22.project*g.b22.project + l.g23.project*g.b23.project
  let q3 := a azimuth + l.g23.project*g.b22.project + l.g33.project*g.b23.project
  ⟨l.lapse, l.g22, l.g23, l.g33, l.b12, l.b13, l.k22, l.k23, l.k33, l.w1, g.shiftY inv q2 q3,
    g.shiftPhi inv q2 q3, 0, 0, 0, 0, 0, 0, 0⟩

def fifth (i : Fin 3) : LJ :=
  let f := g.stage4.tensor l t inv
  let q := Jet.sum3 fun j => (g.transport l t inv i j).project * (g.secondJet j).project
  let a := tanPairA i
  let b := tanPairB i
  let du := (f.linRicci a b).diff t.κ (t.α + t.wt a + t.wt b) t.ω 0
  q - Jet.cut (2:Scalar) * (g.lapse.project*g.lapse.project) * du.project

def firstResponse (c : Scalar) := g.second (g.stageOne l t inv c) t inv

def secondResponse (c d : Scalar) :=
  let x := g.stageOne l t inv c
  let y := g.stageTwo x t inv d
  let z := g.stageThree y t inv d
  g.fifth (g.stageFour z t inv) t inv

end Fields

namespace StationaryMatch
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}
    {e : Data} {g : Base} {l : Incident} {G : ModeJet.Stationary κ J}
    {H : ModeJet.Wave κ α m R S} {t : Rates} {inv : Scalar}
    (h : StationaryMatch e g G) (a : WaveMatch e l H)
    (r : t.Match e κ α m) (u : UnitCut e G inv) (s : ModeJet.Regular J)
include h a r u s

lemma stageThree {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) :
    WaveMatch e (g.stageThree l t inv c) (G.stageThree s H μ) := by
  have f := h.stage2.tensor a r u.stage2 ⟨s.lapse,s.det⟩
  have w := (((model_half e).mul (f.linRicci transverse generator).project).sub
    (Models.zero e)).mul (model_constant e _ _ hc)
  exact ⟨a.lapse, a.g22, a.g23, a.g33, a.b12, a.b13, a.k22, a.k23, a.k33, w, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩

lemma stageFour : WaveMatch e (g.stageFour l t inv) (G.stageFour s H) := by
  have f := h.stage3.tensor a r u.stage3 ⟨s.lapse,s.det⟩
  have four := (model_four e).mul (h.lapse.project.mul h.lapse.project)
  have p := fun i => four.mul (f.linRicci transverse i).project
  have q2 := ((p meridian).add (a.g22.project.mul h.b22.project)).add (a.g23.project.mul h.b23.project)
  have q3 := ((p azimuth).add (a.g23.project.mul h.b22.project)).add (a.g33.project.mul h.b23.project)
  have d := h.det.project.inverse (s := inv) u.det
  have y := ((h.g33.project.mul q2).sub (h.g23.project.mul q3)).neg.mul d
  have z := ((h.g23.project.neg.mul q2).add (h.g22.project.mul q3)).neg.mul d
  exact ⟨a.lapse, a.g22, a.g23, a.g33, a.b12, a.b13, a.k22, a.k23, a.k33, a.w1, y, z, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e⟩

lemma fifth (i : Fin 3) :
    Models e (g.fifth l t inv i) (G.fifth s H i).val := by
  have f := h.stage4.tensor a r u.stage4 ⟨s.lapse,s.det⟩
  have q := Models.sum3 fun j => (h.transport a r u s i j).project.mul (h.secondJet j).project
  have two := (model_two e).mul (h.lapse.project.mul h.lapse.project)
  exact q.sub (two.mul (((f.linRicci (tanPairA i) (tanPairB i)).diff
    (r := α + ModeJet.wt κ (tanPairA i) + ModeJet.wt κ (tanPairB i)) r.k
    (by simp [r.weight,r.a]) r.w 0).project))

end StationaryMatch

end TruthMines.SubextremalKerrHorizonGluing.Expansion
