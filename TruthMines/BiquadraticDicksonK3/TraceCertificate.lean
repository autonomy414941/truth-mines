module

public import TruthMines.BiquadraticDicksonK3.CyclotomicEval
public import TruthMines.BiquadraticDicksonK3.Cyclotomic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic certificates for the real traces and determinant phases

Write the real multiplication coordinates in the basis 1,x,y,xy,
where x is the order-eight trace and y is one minus twice the
order-ten trace at the third power. The certificates compare coefficient
lists, and their soundness is proved for every primitive fortieth root.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {K : Type*} [Field K] {z : K}

def xval (z : K) : K := z^5 + z^35
def yval (z : K) : K := 1 - 2 * (z^12 + z^28)

theorem xval_eq (hz : IsPrimitiveRoot z 40) : xval z = alpha (z^5) := by
  have e : z^35 * z^5 = 1 := by rw [← pow_add]; exact hz.pow_eq_one
  exact congrArg (z^5 + ·) (eq_inv_of_mul_eq_one_left e)

theorem yval_eq (hz : IsPrimitiveRoot z 40) : yval z = 1 - 2 * beta (z^4) := by
  have e : z^28 * z^12 = 1 := by rw [← pow_add]; exact hz.pow_eq_one
  rw [yval, beta, ← pow_mul, show 4*3 = 12 by decide, eq_inv_of_mul_eq_one_left e]

theorem phi (hz : IsPrimitiveRoot z 40) : z^16 - z^12 + z^8 - z^4 + 1 = 0 := by
  have v : z^20 = -1 := (hz.pow (by decide) (show 40 = 20 * 2 by decide)).eq_neg_one_of_two_right
  have hn : z^4 + 1 ≠ 0 := by
    intro he
    have h : z^8 = 1 := by
      rw [show 8 = 4*2 by decide, pow_mul, eq_neg_of_add_eq_zero_left he]
      norm_num
    exact (by decide : ¬ 40 ∣ 8) (hz.dvd_of_pow_eq_one 8 h)
  apply mul_left_cancel₀ hn
  linear_combination v

structure Coordinates where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Coordinates.atPoint {R : Type*} [CommRing R] (v : Coordinates) (x y : R) : R :=
  v.a + v.b*x + (v.c + v.d*x)*y

namespace Coeff

def mono (k : ℕ) := List.replicate k (0 : ℤ) ++ [1]
def xc := add (mono 5) (mono 35)
def yc := add [1] (scale (-2) (add (mono 12) (mono 28)))

def basis (v : Coordinates) :=
  add (add [v.a] (scale v.b xc)) (times (add [v.c] (scale v.d xc)) yc)

def pair (l m : List ℕ) :=
  times (reduce (packed l)) (reduce (rev (packed m)))

def normCheck (l : List ℕ) (p : ℕ) (v : Coordinates) : Prop :=
  l.length = 40 ∧ reduce (add (scale 2 (pair l l)) [-4*(p:ℤ)]) = reduce (basis v)

def phaseCheck (l m : List ℕ) (k : ℕ) : Prop :=
  l.length = 40 ∧ m.length = 40 ∧
    reduce (pair l m) = reduce (times (mono k) (pair m l))

theorem ev_mono (z : K) (k : ℕ) : ev z (mono k) = z^k := by
  induction k with
  | zero => simp [mono, ev]
  | succ k ih =>
    unfold mono at *
    rw [List.replicate_succ, List.cons_append, ev, ih, pow_succ]
    simp [mul_comm]

theorem ev_basis (hz : IsPrimitiveRoot z 40) (v : Coordinates) :
    ev z (basis v) = v.atPoint (xval z) (yval z) := by
  simp only [basis, xc, yc, ev_add, ev_times (phi hz), ev_scale, ev_mono, ev,
    Coordinates.atPoint, xval, yval]
  push_cast
  ring

theorem ev_pair (hz : IsPrimitiveRoot z 40) (l m : List ℕ) (hm : m.length = 40) :
    ev z (pair l m) = horner z l * horner z⁻¹ m := by
  have hl : (packed m).length = 40 := by simpa [packed] using hm
  rw [pair, ev_times (phi hz), ev_reduce (phi hz), ev_reduce (phi hz),
    ev_rev hz.pow_eq_one hl, ev_packed, ev_packed, neg_mul_neg]

theorem norm_spec (hz : IsPrimitiveRoot z 40) {l : List ℕ} {p : ℕ}
    {v : Coordinates} (h : normCheck l p v) :
    2*(horner z l * horner z⁻¹ l - 2*p) = v.atPoint (xval z) (yval z) := by
  have e := congrArg (ev z) h.2
  rw [ev_reduce (phi hz), ev_reduce (phi hz), ev_add, ev_scale, ev_pair hz _ _ h.1,
      ev, ev, ev_basis hz] at e
  push_cast at e
  linear_combination e

theorem phase_spec (hz : IsPrimitiveRoot z 40) {l m : List ℕ} {k : ℕ}
    (h : phaseCheck l m k) :
    horner z l * horner z⁻¹ m = z^k * (horner z m * horner z⁻¹ l) := by
  have e := congrArg (ev z) h.2.2
  rw [ev_reduce (phi hz), ev_reduce (phi hz), ev_times (phi hz), ev_mono,
      ev_pair hz _ _ h.2.1, ev_pair hz _ _ h.1] at e
  exact e

end Coeff
end Sample


end TruthMines.BiquadraticDicksonK3
