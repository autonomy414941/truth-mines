module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionLinear
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionInverse

/-!
# A common factorization for the two orientations of a mode
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Scalar

/-- Changing orientation simultaneously negates the spin and mode,
interchanges the reciprocal factors, and swaps the incident helicities. -/
structure Orientation where
  b : Scalar
  m : Scalar
  τ : Scalar
  σ : Scalar
  a : Linear
  g : Linear

def positive : Orientation :=
  ⟨spinVar, modeVar, plusInv, minusInv, Linear.input 0, Linear.input 1⟩

def negative : Orientation :=
  ⟨-spinVar, -modeVar, minusInv, plusInv, Linear.input 1, Linear.input 0⟩

def act (u : Scalar) (f : Linear) : Linear := f.D₁ + u*f

@[simp] lemma val_act (e : Data) (u : Scalar) (f : Linear) :
    (act u f).val e = L (u.val e) (f.val e) := rfl

def eulerDrift := -(latitude + latitude) * radialInv

namespace Orientation
variable (s : Orientation)

def gap := 1 - s.b^2
def spinI := imaginary * s.b
def Tpos := 1 + s.spinI * latitude
def Tneg := 1 - s.spinI * latitude
def freq (δ : Scalar) := δ + s.spinI * s.m
def shift (δ : Scalar) := -s.spinI * s.freq δ * invH
def twistP := s.spinI * s.τ
def twistN := -s.spinI * s.σ

def j := eulerDrift - s.m * radialInv + s.shift s.gap - s.twistP + s.twistN
def coupling := 6 * s.freq s.gap * (s.Tpos * s.σ)^2 * radialInv^2
def fourth := act s.j (act s.j (act s.j (act s.j s.a))) + s.coupling*s.g

def y := s.m * radialInv - s.shift (s.gap*half) + s.twistP
def x := eulerDrift - s.y
def v := eulerDrift - (-s.m * radialInv + s.shift (s.gap*half) + s.twistN)
def curv := (1+s.b^2) * s.Tneg * radialInv * (s.τ*s.τ)

def shear := act s.y (act s.x s.a) + s.curv*s.a -
  act s.y (act s.y (Linear.input 2))
def trace := act s.x (act s.x s.a) + act s.v (act s.v s.g) -
  (act s.x (act s.y (Linear.input 2)) - s.curv * Linear.input 2)

structure Match (e : Data) (b m : ℝ) (a g : A) : Prop where
  rot : s.b.val e = C b
  mode : s.m.val e = C m
  tp : s.τ.val e = invT b
  tn : s.σ.val e = invT (-b)
  scale : invH.val e = C (h b)⁻¹
  plus : s.a.val e = a
  minus : s.g.val e = g

lemma positive_match (e : Data) : positive.Match e e.b e.m (e.input 0) (e.input 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma negative_match (e : Data) : negative.Match e (-e.b) (-e.m) (e.input 1) (e.input 0) :=
  ⟨by simp [negative], by simp [negative], rfl, by rw [neg_neg]; rfl,
    by rw [h_eq, neg_sq, ← h_eq]; rfl, rfl, rfl⟩

lemma val_drift (e : Data) : eulerDrift.val e = drift := rfl

@[simp] lemma val_radial (e : Data) : radialInv.val e = invR := rfl

namespace Match
variable {s} {e : Data} {b m : ℝ} {a g : A} (u : s.Match e b m a g)
include u

lemma gap : s.gap.val e = C ((1-b^2:ℝ):ℂ) := by simp [Orientation.gap, u.rot]

lemma spinI : s.spinI.val e = C (spin b) := by simp [Orientation.spinI, u.rot, spin]

lemma Tpos : s.Tpos.val e = T b := by simp [Orientation.Tpos, u.spinI, T]

lemma Tneg : s.Tneg.val e = T (-b) := by
  simp [Orientation.Tneg, u.spinI, T, spin_neg, sub_eq_add_neg]
  ring

lemma twistP : s.twistP.val e = twist b := by simp [Orientation.twistP,u.spinI,u.tp,twist]
lemma twistN : s.twistN.val e = twist (-b) := by
  simp [Orientation.twistN,u.spinI,u.tn,twist,spin_neg]

lemma freq {r : Scalar} {δ : ℝ} (hr : r.val e = C δ) :
    (s.freq r).val e = C (frequency b m δ) := by
  have hδ : frequency b m δ = δ + spin b * m := by
    simp [frequency, spin, Complex.ext_iff]
  simp [Orientation.freq, hδ, hr, u.spinI, u.mode]

lemma shift {r : Scalar} {δ : ℝ} (hr : r.val e = C δ) :
    (s.shift r).val e = C (rate b m δ) := by
  simp [Orientation.shift, u.spinI, u.freq hr, u.scale, rate_eq, div_eq_mul_inv]
  ring

lemma j : s.j.val e = connection b m (1-b^2) := by
  simp [Orientation.j, val_drift, u.mode, u.shift u.gap, u.twistP, u.twistN, connection]

lemma coupling : s.coupling.val e = potential b m (1-b^2) := by
  simp [Orientation.coupling, u.freq u.gap, u.Tpos, u.tn, potential, map_ofNat]

lemma fourth (h : s.fourth.val e = 0) : Equation b m (1-b^2) a g := by
  simp only [Orientation.fourth, Linear.val_add, val_act, Linear.val_left, u.coupling, u.j,
    u.plus, u.minus] at h
  unfold Equation
  exact (eq_neg_of_add_eq_zero_left h).trans (by ring)

lemma half : (s.gap*Scalar.half).val e = C (halfGap b) := by
  rw [val_mul, u.gap]
  change C _ * C (2:ℂ)⁻¹ = _
  simp [halfGap, div_eq_mul_inv]

lemma y : s.y.val e = Latitude.y b m := by
  simp [Orientation.y, u.mode, u.shift u.half, u.twistP, Latitude.y]

lemma x : s.x.val e = Latitude.x b m := by simp [Orientation.x, val_drift, u.y, Latitude.x]

lemma v : s.v.val e = Latitude.x (-b) (-m) := by
  simp [Orientation.v, u.mode, u.shift u.half, u.twistN, Latitude.x, Latitude.y,
    val_drift, halfGap_neg, rate_neg]

lemma curvature : s.curv.val e = Latitude.curvature b := by
  simp [Orientation.curv, u.rot, u.Tneg, u.tp, Latitude.curvature, h_eq]

lemma second (h₁ : s.shear.val e = 0) (h₂ : s.trace.val e = 0) :
    Sources (Latitude.x b m) (Latitude.y b m) (Latitude.x (-b) (-m))
      (Latitude.curvature b) a g (e.input 2) := by
  constructor
  · simpa only [Orientation.shear, Linear.val_sub, Linear.val_add, val_act, Linear.val_left,
      Linear.val_input, u.x, u.y, u.curvature, u.plus, sub_eq_zero] using h₁
  · simpa only [Orientation.trace, Linear.val_sub, Linear.val_add, val_act, Linear.val_left,
      Linear.val_input, u.x, u.y, u.v, u.curvature, u.plus, u.minus, sub_eq_zero] using h₂

end Match
end Orientation

end TruthMines.SubextremalKerrHorizonGluing.Expansion
