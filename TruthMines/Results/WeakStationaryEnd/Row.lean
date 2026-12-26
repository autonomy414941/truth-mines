module

public import TruthMines.Results.WeakStationaryEnd.FrameDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # The horizontal matrix and its transverse equation

This is an exact change of variables from the horizontal scalar Vekua
equations. In particular the coefficient matrix is trace-free and has
square −I also at points where the norm has either sign.
-/

variable {g : Sym2Field4} {p : Vec4} {U : Set Vec4}

def aa (g : Sym2Field4) (p : Vec4) := -shift g p / scale g p
def bb (g : Sym2Field4) (p : Vec4) := shift g p * aa g p - scale g p
def cc (g : Sym2Field4) (p : Vec4) := 1 / scale g p

def h₁ (g : Sym2Field4) (p : Vec4) := bi g p - aa g p * br g p
def h₂ (g : Sym2Field4) (p : Vec4) := -cc g p * br g p

def errR (g : Sym2Field4) (p : Vec4) :=
  part 2 (br g) p * X g p + br g p * P g 0 2 p -
    cdot (reL g) (P g 0) 2 p + cdot (imL g) (W g) 2 p

def errI (g : Sym2Field4) (p : Vec4) :=
  part 2 (bi g) p * X g p + bi g p * P g 0 2 p -
    cdot (reL g) (W g) 2 p - cdot (imL g) (P g 0) 2 p

def err₁ (g : Sym2Field4) (p : Vec4) := errI g p - aa g p * errR g p
def err₂ (g : Sym2Field4) (p : Vec4) := -cc g p * errR g p

theorem square (hr : Regular g U p) :
    aa g p ^ 2 + bb g p * cc g p = -1 := by
  have := hr.scale_pos
  unfold bb aa cc
  field_simp
  ring

structure RowsAt (g : Sym2Field4) (p : Vec4) (x y v w l m : ℝ) : Prop where
  fst : v = aa g p * x + bb g p * y + l
  snd : w = cc g p * x - aa g p * y + m

lemma rowsAt_of_eq (hr : Regular g U p) {x y v w r i : ℝ}
    (h₀ : x + shift g p * y - scale g p * w = r)
    (h₁ : v + shift g p * w + scale g p * y = i) :
    RowsAt g p x y v w (i - aa g p * r) (-cc g p * r) := by
  have := hr.scale_pos
  constructor
  · unfold bb aa
    field_simp
    linear_combination shift g p * h₀ + scale g p * h₁
  · unfold aa cc
    field_simp
    linear_combination -h₀

def horizontal (g : Sym2Field4) (x : Scalar) (j : Jx) (p : Vec4) :=
  part j x p + A g j.succ p * part 2 x p

lemma zeroth (h : Stationary g U) (hr : Regular g U p) :
    RowsAt g p (u g 1 p) (u g 2 p) (horiz g 1 (tw g) p) (horiz g 2 (tw g) p)
      (h₁ g p * X g p) (h₂ g p * X g p) := by
  have hrw := rowsAt_of_eq hr (h.vekua_re hr) (h.vekua_im hr)
  rw [h₁, h₂, sub_mul, mul_assoc, mul_assoc]
  exact hrw

lemma transverse (h : Stationary g U) (hr : Regular g U p) :
    RowsAt g p (horizontal g (Xd g 3) 0 p) (horizontal g (Xd g 3) 1 p)
      (horizontal g (tw g 3) 0 p) (horizontal g (tw g 3) 1 p)
      (err₁ g p) (err₂ g p) := by
  apply rowsAt_of_eq (r := errR g p) (i := errI g p) hr
  · have h0 := h.diff_real hr 0 2
    simp only [act, Stationary.dot_reL, Stationary.dot_imL, zero_mul, add_zero] at h0
    have he : P g 0 2 = Xd g 3 := by ext; simp [P]
    rw [he] at h0
    unfold errR horizontal
    rw [he]
    exact h0
  · have h0 := h.diff_imag hr 0 2
    simp only [act, Stationary.dot_reL, Stationary.dot_imL, zero_mul, add_zero] at h0
    have he : P g 0 2 = Xd g 3 := by ext; simp [P]
    rw [he] at h0
    unfold errI horizontal
    rw [he]
    exact h0

theorem Jet.constant {ι : Type*} {l : Filter ι} (s : Scale l) (d : ℝ) :
    Jet s 0 (fun _ => d) d := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const, ?_, fun j => ?_⟩
  · simp
    exact tendsto_const_nhds
  · simp [part, pderiv4]
    exact tendsto_const_nhds

namespace End
variable {ι : Type*} {l : Filter ι} {s : Scale l} {a R : ℝ}
variable (h : End g R a) (hs : Far s)
include h hs

theorem jA : Jet s 0 (aa g) 0 := by
  simpa using! (h.shiftJet hs).neg.div (h.scaleJet hs) one_ne_zero

theorem jB : Jet s 0 (bb g) (-1) := by
  simpa using! ((h.shiftJet hs).mul (h.jA hs)).sub (h.scaleJet hs)

theorem jC : Jet s 0 (cc g) 1 := by
  simpa only [div_one] using! (Jet.constant s 1).div (h.scaleJet hs) one_ne_zero

theorem jh₁ : Jet s 1 (h₁ g) 0 := by
  simpa using! (h.biJet hs).sub ((h.jA hs).mul (h.brJet hs))

theorem jh₂ : Jet s 1 (h₂ g) 0 := by
  simpa only [mul_zero] using! (h.jC hs).neg.mul (h.brJet hs)

end End

end TruthMines.Results.WeakStationaryEnd
