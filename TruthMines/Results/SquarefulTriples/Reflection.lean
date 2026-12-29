module

public import TruthMines.Results.SquarefulTriples.Quadrant

/-!
# Integral reflection on a diagonal conic
-/

@[expose] public section

namespace SquarefulTriples

@[ext]
structure Coord where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace Form

variable (f : Form) {p : Coord}

def value (p : Coord) : ℤ := f.a * p.x^2 + f.b * p.y^2 - f.c * p.z^2

def pairing (p q : Coord) : ℤ := f.a * p.x*q.x + f.b * p.y*q.y - f.c * p.z*q.z

def reflect (p q : Coord) : Coord :=
  ⟨f.value q * p.x - 2*f.pairing p q*q.x,
   f.value q * p.y - 2*f.pairing p q*q.y,
   f.value q * p.z - 2*f.pairing p q*q.z⟩

lemma reflect_value (hp : f.value p = 0) (q : Coord) :
    f.value (f.reflect p q) = 0 := by
  simp only [reflect,value,pairing] at *
  linear_combination (↑f.a*q.x^2 + ↑f.b*q.y^2 - ↑f.c*q.z^2)^2 * hp

lemma reflect_height (hp : f.value p = 0) (q : Coord) :
    (f.reflect p q).z * p.z =
      f.a * (q.z*p.x-q.x*p.z)^2 + f.b * (q.z*p.y-q.y*p.z)^2 := by
  simp only [reflect,value,pairing] at *
  linear_combination -q.z^2 * hp

lemma quad_zero {x y : ℤ} :
    (f.a : ℤ)*x^2 + f.b*y^2 = 0 ↔ x = 0 ∧ y = 0 := by
  have ha : (0 : ℤ) < f.a := by exact_mod_cast f.ha
  have hb : (0 : ℤ) < f.b := by exact_mod_cast f.hb
  constructor
  · intro h
    have h₁ : x^2 ≤ 0 := nonpos_of_mul_nonpos_right (by
      linarith [mul_nonneg hb.le (sq_nonneg y)]) ha
    have h₂ : y^2 ≤ 0 := nonpos_of_mul_nonpos_right (by
      linarith [mul_nonneg ha.le (sq_nonneg x)]) hb
    exact ⟨by nlinarith,by nlinarith⟩
  · rintro ⟨rfl,rfl⟩
    simp

lemma quad_positive {x y : ℤ} (h : ¬(x = 0 ∧ y = 0)) :
    0 < (f.a : ℤ)*x^2 + f.b*y^2 :=
  lt_of_le_of_ne (by positivity) (Ne.symm (mt (f.quad_zero).mp h))

end Form
end SquarefulTriples
