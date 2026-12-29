module

public import TruthMines.Results.RamseyPriceBarrier.Segment
public import TruthMines.Results.DiagonalRamsey.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric lower envelopes of lines

Represent every line by its two intercepts, in the same fixed precision
used in the diagonal Ramsey exponential certificates. The reflected
line is included automatically.
-/

@[expose] public section

open Real Set TruthMines.Results.DiagonalRamsey.Cert

namespace TruthMines.Results.RamseyPriceBarrier

structure Line where
  a : ℕ
  b : ℕ

noncomputable def Line.eval (l : Line) (x y : ℝ) : ℝ :=
  min (val l.a * x + val l.b * y) (val l.b * x + val l.a * y)

def Line.raw (l : Line) (x y : ℕ) : ℕ :=
  min (l.a*x+l.b*y) (l.b*x+l.a*y)

noncomputable def polygon (base : Line) : List Line → Plane
  | [] => base.eval
  | l :: ls => fun x y => min (l.eval x y) (polygon base ls x y)

def rawPolygon (base : Line) : List Line → ℕ → ℕ → ℕ
  | [], x, y => base.raw x y
  | l :: ls, x, y => min (l.raw x y) (rawPolygon base ls x y)

private theorem blend_min {a b c d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t*min a b + (1-t)*min c d ≤ min (t*a+(1-t)*c) (t*b+(1-t)*d) := by
  have hn := sub_nonneg.mpr ht.2
  exact le_min
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hn))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hn))

theorem Line.shape (l : Line) : Shape l.eval where
  cont := by
    unfold Line.eval
    fun_prop
  symm a b := by
    unfold Line.eval
    rw [add_comm (val l.a * b), add_comm (val l.b * b), min_comm]
  scale t a b ht := by
    unfold Line.eval
    rw [mul_min_of_nonneg _ _ ht]
    congr 1 <;> ring
  blend t ht a b c d := by
    unfold Line.eval
    apply (blend_min ht).trans_eq
    congr 1 <;> ring

theorem polygon_shape (base : Line) (ls : List Line) : Shape (polygon base ls) := by
  induction ls with
  | nil => exact base.shape
  | cons l ls ih =>
    rw [polygon]
    exact {
      cont := l.shape.cont.min ih.cont
      symm := fun a b => by rw [l.shape.symm a b, ih.symm a b]
      scale := fun t a b ht => by rw [l.shape.scale _ _ _ ht, ih.scale _ _ _ ht,
        mul_min_of_nonneg _ _ ht]
      blend := fun t ht a b c d => (blend_min ht).trans
        (min_le_min (l.shape.blend _ ht a b c d) (ih.blend _ ht a b c d)) }

theorem polygon_base (base : Line) (ls : List Line) (x y : ℝ) :
    polygon base ls x y ≤ val base.a*x + val base.b*y := by
  induction ls with
  | nil => exact min_le_left _ _
  | cons l ls ih => exact (min_le_right _ _).trans ih

theorem polygon_le (base : Line) {ls : List Line} {l : Line} (hl : l ∈ ls) (x y : ℝ) :
    polygon base ls x y ≤ val l.a*x + val l.b*y := by
  induction ls with
  | nil => simp at hl
  | cons l' ls ih =>
    rcases List.mem_cons.mp hl with rfl | h
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (ih h)

private theorem raw_eval (l : Line) (x y : ℕ) :
    l.eval (x/(scale : ℝ)^2) (y/(scale : ℝ)^2) = (l.raw x y : ℝ)/(scale : ℝ)^3 := by
  simp only [Line.eval, val, Line.raw, Nat.cast_min, Nat.cast_add, Nat.cast_mul,
    ← min_div_div_right (show 0 ≤ (scale : ℝ)^3 by positivity)]
  congr 1 <;> ring

theorem raw_eq (base : Line) (ls : List Line) (x y : ℕ) :
    polygon base ls (x/(scale : ℝ)^2) (y/(scale : ℝ)^2) =
      (rawPolygon base ls x y : ℝ)/(scale : ℝ)^3 := by
  induction ls with
  | nil => exact raw_eval _ _ _
  | cons l ls ih =>
    simp only [polygon, rawPolygon, ih, raw_eval, Nat.cast_min,
      ← min_div_div_right (show 0 ≤ (scale : ℝ)^3 by positivity)]

def Line.high (l : Line) : Bool := plus 2692 1000 (l.a+l.b)

private theorem high_line {l : Line} (h : l.high) :
    2692/1000 < exp (2*l.eval (1/2) (1/2)) := by
  have he := plus_sound h (by decide)
  rw [val_add] at he
  rw [Line.eval, add_comm (val l.b * _), min_self]
  convert he using 2
  norm_num
  ring

theorem high_center {base : Line} {ls : List Line} (hb : base.high)
    (hl : ls.all Line.high) : 2692/1000 < exp (2*polygon base ls (1/2) (1/2)) := by
  induction ls with
  | nil => exact high_line hb
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨ha,hc⟩ := hl
    simp only [polygon]
    rcases min_choice (l.eval (1/2) (1/2)) (polygon base ls (1/2) (1/2)) with he | he
    · rw [he]
      exact high_line ha
    · rw [he]
      exact ih hc

end TruthMines.Results.RamseyPriceBarrier
