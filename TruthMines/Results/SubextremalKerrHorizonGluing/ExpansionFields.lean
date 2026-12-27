module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionNormal
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeTransport
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeStages

/-!
# Ricci contraction and the transported fields
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Expansion

open Substitution Latitude
open TruthMines.BlackHoleUniqueness

/-! ## The curvature contraction in coefficient arithmetic -/

section ExpansionRicci

abbrev I4 := Fin 4

structure Rates where
  κ : Scalar
  α : Scalar
  ω : Scalar

structure Rates.Match (e : Data) (t : Rates) (κ α : ℝ) (m : ℤ) : Prop where
  k : t.κ.val e = C κ
  a : t.α.val e = C α
  w : t.ω.val e = C (Complex.I*m)

def Rates.wt (t : Rates) (i : I4) := if i = 0 then t.κ else (0:Scalar)

lemma Rates.Match.weight {e : Data} {t : Rates} {κ α : ℝ} {m : ℤ} (r : t.Match e κ α m)
    (i : I4) : (t.wt i).val e = C (ModeJet.wt κ i) := by
  by_cases h : i = 0 <;> simp [Rates.wt, ModeJet.wt, h, r.k]

lemma fixed_zero (e : Data) : (0:Scalar).val e = C (Complex.I*(0:ℤ)) := by simp

lemma fixed_half (e : Data) : Scalar.half.val e = C ((1/2:ℝ) : ℂ) := by
  change C (2:ℂ)⁻¹ = _
  simp

lemma model_half (e : Data) :
    Models e (Jet.cut Scalar.half) (ModeJet.base fun _ => ((1/2:ℝ) : ℂ)) :=
  Models.constant (fixed_half e)

structure Tensor where
  rates : Rates
  down : I4 → I4 → SJ
  up : I4 → I4 → SJ
  wave : I4 → I4 → LJ

namespace Tensor
variable (t : Tensor)

def dg (i j l : I4) :=
  (t.down i j).diff t.rates.κ (t.rates.wt i + t.rates.wt j) 0 l
def dh (i j l : I4) :=
  (t.wave i j).diff t.rates.κ (t.rates.α + t.rates.wt i + t.rates.wt j) t.rates.ω l

def lower (l i j : I4) := t.dg j l i + t.dg i l j - t.dg i j l
def linLower (l i j : I4) := t.dh j l i + t.dh i l j - t.dh i j l

def gamma (k i j : I4) :=
  Jet.cut Scalar.half * Jet.sum4 fun l => t.up k l * t.lower l i j

def raise (i j : I4) := Jet.sum4 fun l => t.up i l * t.wave l j
def linUp (i j : I4) := -(Jet.sum4 fun l => t.raise i l * t.up l j)

def linGamma (k i j : I4) :=
  Jet.cut Scalar.half * Jet.sum4 fun l => t.up k l * t.linLower l i j +
    t.linUp k l * t.lower l i j

def dGamma (k i j l : I4) :=
  (t.gamma k i j).diff t.rates.κ (t.rates.wt i + t.rates.wt j - t.rates.wt k) 0 l

def dLinGamma (k i j l : I4) :=
  (t.linGamma k i j).diff t.rates.κ
    (t.rates.α + t.rates.wt i + t.rates.wt j - t.rates.wt k) t.rates.ω l

def ricci (i j : I4) :=
  Jet.sum4 fun k => t.dGamma k j i k - t.dGamma k k i j + Jet.sum4 fun l =>
    t.gamma k k l * t.gamma l j i - t.gamma k j l * t.gamma l k i

def linRicci (i j : I4) :=
  Jet.sum4 fun k => t.dLinGamma k j i k - t.dLinGamma k k i j + Jet.sum4 fun l =>
    t.linGamma k k l * t.gamma l j i + t.gamma k k l * t.linGamma l j i -
      t.linGamma k j l * t.gamma l k i - t.gamma k j l * t.linGamma l k i

variable {κ α : ℝ} {m : ℤ} {g u v : Sym2Field4}

structure Match (e : Data) (G : ModeJet.Metric κ g) (H : ModeJet.Variation κ α m u v) :
    Prop where
  rates : t.rates.Match e κ α m
  down : ∀ i j, Models e (t.down i j) (G.down i j).val
  up : ∀ i j, Models e (t.up i j) (G.up i j).val
  wave : ∀ i j, Models e (t.wave i j) (H i j).val

namespace Match
variable {t} {e : Data} {G : ModeJet.Metric κ g} {H : ModeJet.Variation κ α m u v}
    (h : t.Match e G H)
include h

lemma dg (i j l : I4) : Models e (t.dg i j l)
    (ModeJet.partialJet κ (ModeJet.wt κ i + ModeJet.wt κ j) 0 (G.down i j).val l) :=
  (h.down i j).diff h.rates.k (by simp [h.rates.weight]) (fixed_zero e) l

lemma dh (i j l : I4) : Models e (t.dh i j l)
    (ModeJet.partialJet κ (α + ModeJet.wt κ i + ModeJet.wt κ j) m (H i j).val l) :=
  (h.wave i j).diff h.rates.k (by simp [h.rates.weight, h.rates.a]) h.rates.w l

lemma lower (l i j : I4) : Models e (t.lower l i j) (G.lower l i j).val :=
  ((h.dg j l i).add (h.dg i l j)).sub (h.dg i j l)

lemma linLower (l i j : I4) : Models e (t.linLower l i j) (H.lower l i j).val :=
  ((h.dh j l i).add (h.dh i l j)).sub (h.dh i j l)

lemma gamma (k i j : I4) : Models e (t.gamma k i j) (G.connection k i j).val :=
  (model_half e).mul (Models.sum4 fun l => (h.up k l).mul (h.lower l i j))

lemma raise (i j : I4) : Models e (t.raise i j) (G.raise H i j).val :=
  Models.sum4 fun l => (h.up i l).mul (h.wave l j)

lemma linUp (i j : I4) : Models e (t.linUp i j) (G.invVariation H i j).val :=
  (Models.sum4 fun l => (h.raise i l).mul (h.up l j)).neg

lemma linGamma (k i j : I4) : Models e (t.linGamma k i j) (G.linConnection H k i j).val :=
  (model_half e).mul (Models.sum4 fun l =>
    ((h.up k l).mul (h.linLower l i j)).add ((h.linUp k l).mul (h.lower l i j)))

lemma dGamma (k i j l : I4) : Models e (t.dGamma k i j l)
    (ModeJet.partialJet κ (ModeJet.wt κ i + ModeJet.wt κ j - ModeJet.wt κ k)
      0 (G.connection k i j).val l) :=
  (h.gamma k i j).diff h.rates.k (by simp [h.rates.weight]) (fixed_zero e) l

lemma dLinGamma (k i j l : I4) : Models e (t.dLinGamma k i j l)
    (ModeJet.partialJet κ (α + ModeJet.wt κ i + ModeJet.wt κ j - ModeJet.wt κ k)
      m (G.linConnection H k i j).val l) :=
  (h.linGamma k i j).diff h.rates.k (by simp [h.rates.weight, h.rates.a]) h.rates.w l

lemma ricci (i j : I4) : Models e (t.ricci i j) (G.ricci i j).val :=
  Models.sum4 fun k => ((h.dGamma k j i k).sub (h.dGamma k k i j)).add
    (Models.sum4 fun l => ((h.gamma k k l).mul (h.gamma l j i)).sub
      ((h.gamma k j l).mul (h.gamma l k i)))

lemma linRicci (i j : I4) : Models e (t.linRicci i j) (G.linRicci H i j).val :=
  Models.sum4 fun k => ((h.dLinGamma k j i k).sub (h.dLinGamma k k i j)).add
    (Models.sum4 fun l => ((((h.linGamma k k l).mul (h.gamma l j i)).add
      ((h.gamma k k l).mul (h.linGamma l j i))).sub
      ((h.linGamma k j l).mul (h.gamma l k i))).sub
      ((h.gamma k j l).mul (h.linGamma l k i)))

end Match
end Tensor

end ExpansionRicci

/-! ## The fields retained after each transport step -/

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
