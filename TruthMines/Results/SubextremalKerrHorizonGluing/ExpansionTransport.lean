module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionVariation

/-!
# The transport matrix, drift and angular inversion
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

namespace Fields
variable (g : Base) (l : Incident) (t : Rates) (inv : Scalar)

def transport (i j : Fin 3) : LJ :=
  let a := l.g22.diff t.κ t.α t.ω 1
  let b := l.g23.diff t.κ t.α t.ω 1
  let c := l.g33.diff t.κ t.α t.ω 1
  let two := Jet.cut (2:Scalar)
  let x := g.g22
  let y := two*g.g23
  let z := g.g33
  let mat := ![![x*c+y*b-two*z*a, Jet.cut (-4:Scalar)*x*b+y*a, x*a],
    ![y*c-z*b, -x*c-z*a, -x*b+y*a],
    ![z*c, y*c-Jet.cut (4:Scalar)*z*b, Jet.cut (-2:Scalar)*x*c+y*b+z*a]]
  let d := (Jet.cut (4:Scalar) * g.det).inverse (Scalar.half*Scalar.half*inv)
  (-(mat i j)*d).project

def shiftY (p q : LJ) :=
  -(g.g33.project*p - g.g23.project*q) * g.det.project.inverse inv

def shiftPhi (p q : LJ) :=
  -(-g.g23.project*p + g.g22.project*q) * g.det.project.inverse inv

def drift : LJ :=
  let a := (l.g22.diff t.κ t.α t.ω 1).project
  let b := (l.g23.diff t.κ t.α t.ω 1).project
  let c := (l.g33.diff t.κ t.α t.ω 1).project
  let two := Jet.cut (2:Scalar)
  let tr := g.g33.project*a + g.g22.project*c - two*g.g23.project*b
  let w := two*l.lapse*g.lapse.inverse 1
  (w.diff t.κ t.α t.ω 1).project - tr*(two*g.det.project).inverse (Scalar.half*inv)

def k (i : Fin 3) := ![g.k22, g.k23, g.k33] i
def secondJet (i : Fin 3) := ![g.h22, g.h23, g.h33] i

end Fields

namespace StationaryMatch
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}
    {e : Data} {g : Base} {l : Incident} {G : ModeJet.Stationary κ J}
    {H : ModeJet.Wave κ α m R S} {t : Rates} {inv : Scalar}
    (h : StationaryMatch e g G) (a : WaveMatch e l H)
    (r : t.Match e κ α m) (u : UnitCut e G inv) (s : ModeJet.Regular J)

include h

lemma k (i : Fin 3) : Models e (g.k i) (G.k i).val := by
  cases i using ModeJet.three
  · exact h.k22
  · exact h.k23
  · exact h.k33

lemma secondJet (i : Fin 3) : Models e (g.secondJet i) (G.h i).val := by
  cases i using ModeJet.three
  · exact h.h22
  · exact h.h23
  · exact h.h33

include u s

lemma shiftY {p q : LJ} {x y x' y' : ModeJet.Scalar}
    {P : ModeJet.Symbol κ α m x x'} {Q : ModeJet.Symbol κ α m y y'}
    (hp : Models e p P.val) (hq : Models e q Q.val) :
    Models e (g.shiftY inv p q) (G.shiftY s P Q).val :=
  ((h.g33.project.mul hp).sub (h.g23.project.mul hq)).neg.mul
    (h.det.project.inverse u.det)

lemma shiftPhi {p q : LJ} {x y x' y' : ModeJet.Scalar}
    {P : ModeJet.Symbol κ α m x x'} {Q : ModeJet.Symbol κ α m y y'}
    (hp : Models e p P.val) (hq : Models e q Q.val) :
    Models e (g.shiftPhi inv p q) (G.shiftPhi s P Q).val :=
  ((h.g23.project.neg.mul hp).add (h.g22.project.mul hq)).neg.mul
    (h.det.project.inverse u.det)

include a r

lemma drift : Models e (g.drift l t inv) (G.drift s H).val := by
  have x := (a.g22.diff r.k r.a r.w 1).project
  have y := (a.g23.diff r.k r.a r.w 1).project
  have z := (a.g33.diff r.k r.a r.w 1).project
  have tr := ((h.g33.project.mul x).add (h.g22.project.mul z)).sub
    (((model_two e).mul h.g23.project).mul y)
  have w := ((model_two e).mul a.lapse).mul (h.lapse.inverse (s := 1)
    (by intro z; simp [u.lapse]))
  have d := ((model_two e).mul h.det.project).inverse (s := Scalar.half*inv) (by
    intro z
    simp [ModeJet.base, u.det, fixed_half, mul_comm])
  exact (w.diff r.k r.a r.w 1).project.sub (tr.mul d)

lemma transport (i j : Fin 3) : Models e (g.transport l t inv i j) (G.transport s H i j).val := by
  have x := a.g22.diff r.k r.a r.w 1
  have y := a.g23.diff r.k r.a r.w 1
  have z := a.g33.diff r.k r.a r.w 1
  have two := model_two e
  have v := two.mul h.g23
  have d := ((model_four e).mul h.det).inverse (s := Scalar.half*Scalar.half*inv) (by
    intro z
    simp [ModeJet.base, u.det, fixed_half]
    ring)
  cases i using ModeJet.three <;> cases j using ModeJet.three
  · exact ((((h.g22.mul z).add (v.mul y)).sub ((two.mul h.g33).mul x)).neg.mul d).project
  · exact ((((model_negFour e).mul h.g22).mul y).add (v.mul x)).neg.mul d |>.project
  · exact ((h.g22.mul x).neg.mul d).project
  · exact (((v.mul z).sub (h.g33.mul y)).neg.mul d).project
  · exact (((h.g22.neg.mul z).sub (h.g33.mul x)).neg.mul d).project
  · exact (((h.g22.neg.mul y).add (v.mul x)).neg.mul d).project
  · exact ((h.g33.mul z).neg.mul d).project
  · exact (((v.mul z).sub (((model_four e).mul h.g33).mul y)).neg.mul d).project
  · exact (((((model_negTwo e).mul h.g22).mul z).add (v.mul y)).add
      (h.g33.mul x)).neg.mul d |>.project

end StationaryMatch

end TruthMines.SubextremalKerrHorizonGluing.Expansion
