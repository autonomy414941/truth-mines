module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionNormal
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeTransport

/-!
# The curvature contraction in coefficient arithmetic
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness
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

end TruthMines.SubextremalKerrHorizonGluing.Expansion
