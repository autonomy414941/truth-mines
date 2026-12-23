module

public import TruthMines.BiquadraticDicksonK3.SampleTraces
public import TruthMines.BiquadraticDicksonK3.PowerTraces
public import TruthMines.BiquadraticDicksonK3.Radicals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Specializing integral expressions in the two radicals

Coordinates of integral expressions in √2 and √5 specialize even in
positive characteristic. Rational linear independence at any embedding
in characteristic zero therefore permits testing nonvanishing by reduction
at a different prime. No map of fields between different characteristics
is used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample.Coordinates

variable {R : Type*} [CommRing R] {x y : R}

def const (n : ℤ) : Coordinates := ⟨n,0,0,0⟩
def sub (u v : Coordinates) : Coordinates := ⟨u.a-v.a, u.b-v.b, u.c-v.c, u.d-v.d⟩

def mul (u v : Coordinates) : Coordinates :=
  ⟨u.a*v.a + 2*u.b*v.b + 5*u.c*v.c + 10*u.d*v.d,
   u.a*v.b + u.b*v.a + 5*u.c*v.d + 5*u.d*v.c,
   u.a*v.c + u.c*v.a + 2*u.b*v.d + 2*u.d*v.b,
   u.a*v.d + u.d*v.a + u.b*v.c + u.c*v.b⟩

theorem at_const (x y : R) (n : ℤ) : (const n).atPoint x y = (n : R) := by
  simp [const, atPoint]

theorem at_sub (x y : R) (u v : Coordinates) :
    (u.sub v).atPoint x y = u.atPoint x y - v.atPoint x y := by
  simp only [sub, atPoint, Int.cast_sub]
  ring

theorem at_mul (hx : x^2 = 2) (hy : y^2 = 5) (u v : Coordinates) :
    (u.mul v).atPoint x y = u.atPoint x y * v.atPoint x y := by
  simp only [mul, atPoint]
  push_cast
  linear_combination
    - ((u.b : R) + u.d*y) * ((v.b : R) + v.d*y) * hx -
    ((u.c : R)*v.c + (u.c : R)*v.d*x + (u.d : R)*v.c*x + 2*(u.d : R)*v.d) * hy

def expansion (v : Coordinates) (m : ℕ) : ℕ → Coordinates
  | 0 => const 0
  | 1 => const 1
  | n+2 => (v.mul (v.expansion m (n+1))).sub
      ((const ((m:ℤ)^2)).mul (v.expansion m n))

theorem at_expansion (hx : x^2 = 2) (hy : y^2 = 5) (v : Coordinates) (m n : ℕ) :
    (v.expansion m n).atPoint x y = seq (v.atPoint x y) (m:R) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [expansion, at_const, seq]
  | one => simp [expansion, at_const, seq]
  | more n ih ih' =>
    rw [expansion, at_sub, at_mul hx hy, at_mul hx hy, ih, ih', at_const, seq_step]
    push_cast
    rfl

def numer (v : Coordinates) (m n : ℕ) : Coordinates :=
  ((const 2).mul (v.expansion m (n+1))).sub (v.mul (v.expansion m n))

theorem at_numer (hx : x^2 = 2) (hy : y^2 = 5) (v : Coordinates) (m n : ℕ) :
    (v.numer m n).atPoint x y = powerNumer (v.atPoint x y) (m:R) n := by
  rw [numer, at_sub, at_mul hx hy, at_mul hx hy, at_const, at_expansion hx hy, at_expansion hx hy]
  simp [powerNumer]

variable {K : Type*} [Field K] [CharZero K] {a b : K}

theorem specialize (ha : a^2 = 2) (hb : b^2 = 5) {v : Coordinates}
    (h : v.atPoint a b = 0) (x y : R) : v.atPoint x y = 0 := by
  have e := four_scalars ha hb (a := (v.a:ℚ)) (b := (v.b:ℚ)) (c := (v.c:ℚ))
    (d := (v.d:ℚ)) (by simpa [atPoint] using h)
  simp only [Int.cast_eq_zero] at e
  simp [atPoint, e.1, e.2.1, e.2.2.1, e.2.2.2]

theorem transfer_sq (ha : a^2 = 2) (hb : b^2 = 5) {u v : Coordinates}
    (h : u.atPoint a b ^ 2 = v.atPoint a b ^ 2) (hx : x^2 = 2) (hy : y^2 = 5) :
    u.atPoint x y ^ 2 = v.atPoint x y ^ 2 := by
  have e := specialize ha hb (v := (u.mul u).sub (v.mul v)) (by
    rw [at_sub, at_mul ha hb, at_mul ha hb, ← sq, ← sq, h, sub_self]) x y
  rw [at_sub, at_mul hx hy, at_mul hx hy, ← sq, ← sq] at e
  exact sub_eq_zero.mp e

end Sample.Coordinates


end TruthMines.BiquadraticDicksonK3
