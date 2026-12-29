module

public import TruthMines.Results.PowerMoment.Triples

/-! # Rational parametrization of the normalized quarter circle -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def leg (a x : ℕ) := √(a:ℝ) * x
def arc (a b c : ℕ) (x : Triple) :=
  leg a (x 0) / (leg c (x 2) + leg b (x 1))

variable {a b c B : ℕ} {x y : Triple}

lemma leg_pos {n : ℕ} (ha : 0 < a) (hn : 0 < n) : 0 < leg a n := by
  unfold leg
  positivity

lemma leg_sq (a x : ℕ) : (leg a x)^2 = ((a*x^2:ℕ):ℝ) := by
  rw [leg,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

lemma Conic.circle (h : Conic a b c x) :
    (leg a (x 0))^2 + (leg b (x 1))^2 = (leg c (x 2))^2 := by
  rw [leg_sq,leg_sq,leg_sq,← Nat.cast_add,h]

lemma arc_bounds (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : Box B x) (h : Conic a b c x) :
    0 < arc a b c x ∧ arc a b c x ≤ 1 := by
  have p := leg_pos ha (hx 0).1
  have q := leg_pos hb (hx 1).1
  have r := leg_pos hc (hx 2).1
  exact ⟨div_pos p (by positivity),(div_le_one (by positivity)).mpr (by
    nlinarith [h.circle,sq_nonneg (leg b (x 1))])⟩

lemma circle_param {u v w : ℝ} (h : u^2+v^2 = w^2) (p : 0 < w + v) :
    let t := u / (w+v)
    (1+t^2)*u = 2*t*w ∧ (1+t^2)*v = (1-t^2)*w := by
  dsimp
  constructor
  · field_simp
    linear_combination u*h
  · field_simp
    linear_combination (v+w)*h

lemma arc_param (hb : 0 < b) (hc : 0 < c) (hx : Box B x) (h : Conic a b c x) :
    (1+(arc a b c x)^2)*leg a (x 0) = 2*arc a b c x*leg c (x 2) ∧
    (1+(arc a b c x)^2)*leg b (x 1) = (1-(arc a b c x)^2)*leg c (x 2) :=
  circle_param h.circle (add_pos (leg_pos hc (hx 2).1) (leg_pos hb (hx 1).1))

lemma arc_inj (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : Box B x) (px : Primitive x) (h : Conic a b c x)
    (hy : Box B y) (py : Primitive y) (g : Conic a b c y)
    (he : arc a b c x = arc a b c y) : x = y := by
  have u := arc_param hb hc hx h
  have v := arc_param hb hc hy g
  rw [← he] at v
  apply eq_of_cross hx px py
  intro i
  fin_cases i
  · have hh : (1+(arc a b c x)^2)*√(a:ℝ)*(x 0*y 2:ℝ) =
        (1+(arc a b c x)^2)*√(a:ℝ)*(y 0*x 2:ℝ) := by
      unfold leg at *
      linear_combination (y 2:ℝ)*u.1 - (x 2:ℝ)*v.1
    exact_mod_cast mul_left_cancel₀ (by positivity) hh
  · have hh : (1+(arc a b c x)^2)*√(b:ℝ)*(x 1*y 2:ℝ) =
        (1+(arc a b c x)^2)*√(b:ℝ)*(y 1*x 2:ℝ) := by
      unfold leg at *
      linear_combination (y 2:ℝ)*u.2 - (x 2:ℝ)*v.2
    exact_mod_cast mul_left_cancel₀ (by positivity) hh
  · exact mul_comm _ _

end PowerMoment
