module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionTransport

/-!
# The first two transport stages on the cut
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

/-
Keep a single term for each finite index. Distinct proofs of the bound in
`Fin.ofNat` can otherwise force reduction of a full component of the
curvature tensor during dependent type checking.
-/
def transverse : I4 := 0
def generator : I4 := 1
def meridian : I4 := 2
def azimuth : I4 := 3
def yy : Fin 3 := 0
def yPhi : Fin 3 := 1
def phiPhi : Fin 3 := 2

namespace Fields
variable (g : Base) (l : Incident) (t : Rates) (inv : Scalar)

def firstDelta (c : Scalar) (p : SJ) (i : I4) : LJ :=
  let f := g.stage0.tensor l t inv
  (g.drift l t inv * p.project -
    Jet.cut (4:Scalar) * (g.lapse.project*g.lapse.project) * (f.linRicci generator i).project -
    Jet.cut (8:Scalar) * g.lapse.project * l.lapse.project * (f.ricci generator i).project) * Jet.cut c

def stageOne (c : Scalar) : Incident :=
  let p2 := -(g.g22*g.b12 + g.g23*g.b13)
  let p3 := -(g.g23*g.b12 + g.g33*g.b13)
  let d := g.firstDelta l t inv c
  let q2 := d p2 meridian + l.g22.project*g.b12.project + l.g23.project*g.b13.project
  let q3 := d p3 azimuth + l.g23.project*g.b12.project + l.g33.project*g.b13.project
  ⟨l.lapse, l.g22, l.g23, l.g33, g.shiftY inv q2 q3, g.shiftPhi inv q2 q3, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0⟩

def second (i : Fin 3) : LJ :=
  let f := g.stage1.tensor l t inv
  let q := Jet.sum3 fun j => (g.transport l t inv i j).project * (g.k j).project
  let a := tanPairA i
  let b := tanPairB i
  q - Jet.cut (2:Scalar) * (g.lapse.project*g.lapse.project) * (f.linRicci a b).project -
    Jet.cut (4:Scalar) * g.lapse.project * l.lapse.project * (f.ricci a b).project

def stageTwo (c : Scalar) : Incident :=
  let k (i : Fin 3) := g.second l t inv i * Jet.cut c
  ⟨l.lapse, l.g22, l.g23, l.g33, l.b12, l.b13, k yy, k yPhi, k phiPhi, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end Fields

namespace StationaryMatch
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}
    {e : Data} {g : Base} {l : Incident} {G : ModeJet.Stationary κ J}
    {H : ModeJet.Wave κ α m R S} {t : Rates} {inv : Scalar}
    (h : StationaryMatch e g G) (a : WaveMatch e l H)
    (r : t.Match e κ α m) (u : UnitCut e G inv) (s : ModeJet.Regular J)
include h a r u s

lemma firstDelta {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ))
    {p : SJ} {P : ModeJet.Profile} (hp : Models e p P) (i : I4) :
    let F := G.stage0.metric s.lapse s.det
    let L := ModeJet.Wave.variation G.stage0 H
    let o := ModeJet.base (G.lapse.val 0)
    let w := ModeJet.base (H.lapse.val 0)
    let conv := ModeJet.convolution
    let four := conv (ModeJet.base fun _ => ((4:ℝ):ℂ)) (conv o o)
    let eight := conv (conv (ModeJet.base fun _ => ((8:ℝ):ℂ)) o) w
    let q := conv (G.drift s H).val (ModeJet.base (P 0))
    let a := conv four (ModeJet.base ((F.linRicci L generator i).val 0))
    let b := conv eight (ModeJet.base ((F.ricci generator i).val 0))
    Models e (g.firstDelta l t inv c p i) (conv (q - a - b) (ModeJet.base fun _ => ((μ⁻¹:ℝ):ℂ))) := by
  have f := h.stage0.tensor a r u.stage0 ⟨s.lapse,s.det⟩
  have drift := h.drift a r u s
  have o := h.lapse.project
  have four := (model_four e).mul (o.mul o)
  have eight := ((model_constant e 8 8 (by simp [map_ofNat])).mul o).mul a.lapse.project
  exact (((drift.mul hp.project).sub (four.mul (f.linRicci generator i).project)).sub
    (eight.mul (f.ricci generator i).project)).mul (model_constant e _ _ hc)

lemma stageOne {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) :
    WaveMatch e (g.stageOne l t inv c) (G.stageOne s H μ) := by
  have p2 := ((h.g22.mul h.b12).add (h.g23.mul h.b13)).neg
  have p3 := ((h.g23.mul h.b12).add (h.g33.mul h.b13)).neg
  have delta2 := h.firstDelta a r u s hc p2 meridian
  have delta3 := h.firstDelta a r u s hc p3 azimuth
  have q2 := (delta2.add (a.g22.project.mul h.b12.project)).add (a.g23.project.mul h.b13.project)
  have q3 := (delta3.add (a.g23.project.mul h.b12.project)).add (a.g33.project.mul h.b13.project)
  have d := h.det.project.inverse (s := inv) u.det
  have y := ((h.g33.project.mul q2).sub (h.g23.project.mul q3)).neg.mul d
  have z := ((h.g23.project.neg.mul q2).add (h.g22.project.mul q3)).neg.mul d
  exact ⟨a.lapse, a.g22, a.g23, a.g33, y, z, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e⟩

lemma second (i : Fin 3) :
    Models e (g.second l t inv i) (G.second s H i).val := by
  have f := h.stage1.tensor a r u.stage1 ⟨s.lapse,s.det⟩
  have q := Models.sum3 fun j => (h.transport a r u s i j).project.mul (h.k j).project
  have o := h.lapse.project
  have two := (model_two e).mul (o.mul o)
  have four := ((model_four e).mul o).mul a.lapse.project
  exact (q.sub (two.mul (f.linRicci (tanPairA i) (tanPairB i)).project)).sub
    (four.mul (f.ricci (tanPairA i) (tanPairB i)).project)

lemma order2 {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) (i : Fin 3) :
    Models e (g.second l t inv i * Jet.cut c) ((G.second s H i).divConst μ).val :=
  (h.second a r u s i).mul (model_constant e _ _ hc)

lemma stageTwo {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) :
    WaveMatch e (g.stageTwo l t inv c) (G.stageTwo s H μ) := by
  have k := h.order2 a r u s hc
  exact ⟨a.lapse, a.g22, a.g23, a.g33, a.b12, a.b13, k yy, k yPhi, k phiPhi, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩
end StationaryMatch

end TruthMines.SubextremalKerrHorizonGluing.Expansion
