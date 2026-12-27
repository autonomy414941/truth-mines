module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionRicci
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeStages

/-!
# The fields retained after each transport step
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

structure Fields (R : Type) [Values R] where
  lapse : Jet R := 0
  g22 : Jet R := 0
  g23 : Jet R := 0
  g33 : Jet R := 0
  b12 : Jet R := 0
  b13 : Jet R := 0
  k22 : Jet R := 0
  k23 : Jet R := 0
  k33 : Jet R := 0
  w1 : Jet R := 0
  b22 : Jet R := 0
  b23 : Jet R := 0
  h22 : Jet R := 0
  h23 : Jet R := 0
  h33 : Jet R := 0
  w2 : Jet R := 0
  b32 : Jet R := 0
  b33 : Jet R := 0
  tau3 : Jet R := 0

abbrev Base := Fields Scalar
abbrev Incident := Fields Linear

namespace Fields
variable {R : Type} [Values R] (g : Fields R)

def stage0 : Fields R :=
  ⟨g.lapse, g.g22, g.g23, g.g33, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0⟩

def stage1 : Fields R :=
  ⟨g.lapse, g.g22, g.g23, g.g33, g.b12,
    g.b13, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0⟩

def stage2 : Fields R :=
  ⟨g.lapse, g.g22, g.g23, g.g33, g.b12,
    g.b13, g.k22, g.k23, g.k33, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0⟩

def stage3 : Fields R :=
  ⟨g.lapse, g.g22, g.g23, g.g33, g.b12,
    g.b13, g.k22, g.k23, g.k33, g.w1,
    0, 0, 0, 0, 0,
    0, 0, 0, 0⟩

def stage4 : Fields R :=
  ⟨g.lapse, g.g22, g.g23, g.g33, g.b12,
    g.b13, g.k22, g.k23, g.k33, g.w1,
    g.b22, g.b23, 0, 0, 0,
    0, 0, 0, 0⟩

end Fields

structure StationaryMatch {κ : ℝ} {J : DoubleNullJetData4}
    (e : Data) (g : Fields Scalar) (G : ModeJet.Stationary κ J) : Prop where
  lapse : Models e g.lapse G.lapse.val
  g22 : Models e g.g22 G.g22.val
  g23 : Models e g.g23 G.g23.val
  g33 : Models e g.g33 G.g33.val
  b12 : Models e g.b12 G.b12.val
  b13 : Models e g.b13 G.b13.val
  k22 : Models e g.k22 G.k22.val
  k23 : Models e g.k23 G.k23.val
  k33 : Models e g.k33 G.k33.val
  w1 : Models e g.w1 G.w1.val
  b22 : Models e g.b22 G.b22.val
  b23 : Models e g.b23 G.b23.val
  h22 : Models e g.h22 G.h22.val
  h23 : Models e g.h23 G.h23.val
  h33 : Models e g.h33 G.h33.val
  w2 : Models e g.w2 G.w2.val
  b32 : Models e g.b32 G.b32.val
  b33 : Models e g.b33 G.b33.val
  tau3 : Models e g.tau3 G.tau3.val

structure WaveMatch {κ α : ℝ} {m : ℤ} {R S : DoubleNullJetData4}
    (e : Data) (l : Fields Linear) (H : ModeJet.Wave κ α m R S) : Prop where
  lapse : Models e l.lapse H.lapse.val
  g22 : Models e l.g22 H.g22.val
  g23 : Models e l.g23 H.g23.val
  g33 : Models e l.g33 H.g33.val
  b12 : Models e l.b12 H.b12.val
  b13 : Models e l.b13 H.b13.val
  k22 : Models e l.k22 H.k22.val
  k23 : Models e l.k23 H.k23.val
  k33 : Models e l.k33 H.k33.val
  w1 : Models e l.w1 H.w1.val
  b22 : Models e l.b22 H.b22.val
  b23 : Models e l.b23 H.b23.val
  h22 : Models e l.h22 H.h22.val
  h23 : Models e l.h23 H.h23.val
  h33 : Models e l.h33 H.h33.val
  w2 : Models e l.w2 H.w2.val
  b32 : Models e l.b32 H.b32.val
  b33 : Models e l.b33 H.b33.val
  tau3 : Models e l.tau3 H.tau3.val

def Base.det (g : Base) := g.g22 * g.g33 - g.g23 * g.g23

namespace StationaryMatch
variable {κ : ℝ} {J : DoubleNullJetData4} {e : Data}
    {g : Base} {G : ModeJet.Stationary κ J} (h : StationaryMatch e g G)
include h

lemma det : Models e g.det G.det.val := (h.g22.mul h.g33).sub (h.g23.mul h.g23)

lemma stage0 : StationaryMatch e g.stage0 G.stage0 :=
  ⟨h.lapse, h.g22, h.g23, h.g33,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩

lemma stage1 : StationaryMatch e g.stage1 G.stage1 :=
  ⟨h.lapse, h.g22, h.g23, h.g33,
    h.b12, h.b13, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩

lemma stage2 : StationaryMatch e g.stage2 G.stage2 :=
  ⟨h.lapse, h.g22, h.g23, h.g33,
    h.b12, h.b13, h.k22, h.k23,
    h.k33, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩

lemma stage3 : StationaryMatch e g.stage3 G.stage3 :=
  ⟨h.lapse, h.g22, h.g23, h.g33,
    h.b12, h.b13, h.k22, h.k23,
    h.k33, h.w1, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩

lemma stage4 : StationaryMatch e g.stage4 G.stage4 :=
  ⟨h.lapse, h.g22, h.g23, h.g33,
    h.b12, h.b13, h.k22, h.k23,
    h.k33, h.w1, h.b22, h.b23,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩
end StationaryMatch

structure UnitCut {κ : ℝ} {J : DoubleNullJetData4} (e : Data) (G : ModeJet.Stationary κ J)
    (inv : Scalar) : Prop where
  lapse : ∀ z : inside, G.lapse.val 0 z = 1
  det : ∀ z : inside, ev z (inv.val e) = (G.det.val 0 z)⁻¹

namespace UnitCut
variable {κ : ℝ} {J : DoubleNullJetData4} {e : Data} {G : ModeJet.Stationary κ J}
    {inv : Scalar} (h : UnitCut e G inv)
include h
lemma stage0 : UnitCut e G.stage0 inv := ⟨h.lapse,h.det⟩
lemma stage1 : UnitCut e G.stage1 inv := ⟨h.lapse,h.det⟩
lemma stage2 : UnitCut e G.stage2 inv := ⟨h.lapse,h.det⟩
lemma stage3 : UnitCut e G.stage3 inv := ⟨h.lapse,h.det⟩
lemma stage4 : UnitCut e G.stage4 inv := ⟨h.lapse,h.det⟩
end UnitCut

end TruthMines.SubextremalKerrHorizonGluing.Expansion
