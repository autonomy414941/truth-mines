module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionCheck

/-!
# Replacing the value of a transport field at the cut
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

/-- Only the zeroth coefficient is replaced. Higher coefficients, including those
of a field not known to be constant on normal rays, are left untouched. -/
def Jet.recenter (a : LJ) (x : Linear) : LJ :=
  ⟨fun n => match n with
    | 0 => some x
    | k+1 => a.terms (k+1)⟩

lemma Models.recenter {e : Data} {a : LJ} {x : Linear} {p : ModeJet.Profile}
    (h : Models e a p) (h' : Kerr.Same (a.atOrder 0) x) :
    Models e (a.recenter x) p := by
  rintro (_ | n) z
  · change ev z (x.val e) = _
    rw [← h' e]
    exact h 0 z
  · exact h (n+1) z

namespace Fields
variable (l : Incident)

def setFirst (y z : Linear) : Incident :=
  { l with b12 := l.b12.recenter y, b13 := l.b13.recenter z }

def setCurvature (x y z : Linear) : Incident :=
  { l with k22 := l.k22.recenter x, k23 := l.k23.recenter y, k33 := l.k33.recenter z }

def setRedshift (x : Linear) : Incident :=
  { l with w1 := l.w1.recenter x }

def setSecond (y z : Linear) : Incident :=
  { l with b22 := l.b22.recenter y, b23 := l.b23.recenter z }

end Fields

namespace WaveMatch
variable {κ α : ℝ} {m : ℤ} {R S : DoubleNullJetData4}
    {e : Data} {l : Incident} {H : ModeJet.Wave κ α m R S} (a : WaveMatch e l H)
    {x y z : Linear}
open Kerr
include a

lemma setFirst (hy : Same (l.b12.atOrder 0) y)
    (hz : Same (l.b13.atOrder 0) z) :
    WaveMatch e (l.setFirst y z) H :=
  ⟨a.lapse, a.g22, a.g23, a.g33, a.b12.recenter hy,
    a.b13.recenter hz, a.k22, a.k23, a.k33, a.w1,
    a.b22, a.b23, a.h22, a.h23, a.h33,
    a.w2, a.b32, a.b33, a.tau3⟩

lemma setCurvature (hx : Same (l.k22.atOrder 0) x)
    (hy : Same (l.k23.atOrder 0) y)
    (hz : Same (l.k33.atOrder 0) z) :
    WaveMatch e (l.setCurvature x y z) H :=
  ⟨a.lapse, a.g22, a.g23, a.g33, a.b12,
    a.b13, a.k22.recenter hx, a.k23.recenter hy, a.k33.recenter hz, a.w1,
    a.b22, a.b23, a.h22, a.h23, a.h33,
    a.w2, a.b32, a.b33, a.tau3⟩

lemma setRedshift (hx : Same (l.w1.atOrder 0) x) :
    WaveMatch e (l.setRedshift x) H :=
  ⟨a.lapse, a.g22, a.g23, a.g33, a.b12,
    a.b13, a.k22, a.k23, a.k33, a.w1.recenter hx,
    a.b22, a.b23, a.h22, a.h23, a.h33,
    a.w2, a.b32, a.b33, a.tau3⟩

lemma setSecond (hy : Same (l.b22.atOrder 0) y)
    (hz : Same (l.b23.atOrder 0) z) :
    WaveMatch e (l.setSecond y z) H :=
  ⟨a.lapse, a.g22, a.g23, a.g33, a.b12,
    a.b13, a.k22, a.k23, a.k33, a.w1,
    a.b22.recenter hy, a.b23.recenter hz, a.h22, a.h23, a.h33,
    a.w2, a.b32, a.b33, a.tau3⟩

end WaveMatch

end TruthMines.SubextremalKerrHorizonGluing.Expansion
