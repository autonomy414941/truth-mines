module

public import TruthMines.BiquadraticDicksonK3.CharacterSum
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Checking the cyclotomic arithmetic

Coefficient lists in ascending order provide exact arithmetic at a
root z of Φ₄₀. The only reduction step is multiplication by z, using
z¹⁶ = z¹² - z⁸ + z⁴ - 1. The lemmas here prove every step preserves
evaluation, including the reverse list used for complex conjugation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample.Coeff

def add : List ℤ → List ℤ → List ℤ
  | [], s => s
  | r, [] => r
  | a::r, b::s => (a+b) :: add r s

def scale (a : ℤ) (r : List ℤ) := r.map (fun v => a*v)

def shift : List ℤ → List ℤ
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p] =>
    [-p,a,b,c,d+p,e,f,g,h-p,i,j,k,l+p,m,n,o]
  | r => 0 :: r

def reduce : List ℤ → List ℤ
  | [] => []
  | a::r => add [a] (shift (reduce r))

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::r, s => add (scale a s) (shift (times r s))

def packed (l : List ℕ) := l.map (fun i : ℕ => -(i : ℤ))
def rev (r : List ℤ) := 0 :: r.reverse

variable {K : Type*} [Field K] {z : K}

def ev (z : K) : List ℤ → K
  | [] => 0
  | a::r => a + z * ev z r

theorem ev_add (z : K) (r s : List ℤ) : ev z (add r s) = ev z r + ev z s := by
  induction r generalizing s with
  | nil => simp [add, ev]
  | cons a r ih =>
    cases s with
    | nil => simp [add, ev]
    | cons b s => rw [add, ev, ih, ev, ev, Int.cast_add]; ring

theorem ev_scale (z : K) (a : ℤ) (r : List ℤ) : ev z (scale a r) = a * ev z r := by
  unfold scale
  induction r with
  | nil => simp [ev]
  | cons b r ih => rw [List.map_cons, ev, ih, ev, Int.cast_mul]; ring

theorem ev_shift (hz : z^16 - z^12 + z^8 - z^4 + 1 = 0) (r : List ℤ) :
    ev z (shift r) = z * ev z r := by
  unfold shift
  split
  · rename_i a b c d e f g h i j k l m n o p
    simp only [ev, Int.cast_neg, Int.cast_add, Int.cast_sub]
    linear_combination -(p : K)*hz
  · simp [ev]

theorem ev_reduce (hz : z^16 - z^12 + z^8 - z^4 + 1 = 0) (r : List ℤ) :
    ev z (reduce r) = ev z r := by
  induction r with
  | nil => rfl
  | cons a r ih => rw [reduce, ev_add, ev_shift hz, ih, ev, ev, ev]; ring

theorem ev_times (hz : z^16 - z^12 + z^8 - z^4 + 1 = 0) (r s : List ℤ) :
    ev z (times r s) = ev z r * ev z s := by
  induction r with
  | nil => simp [times, ev]
  | cons a r ih => rw [times, ev_add, ev_scale, ev_shift hz, ih, ev]; ring

theorem ev_append (z : K) (r s : List ℤ) :
    ev z (r ++ s) = ev z r + z^r.length * ev z s := by
  induction r with
  | nil => simp [ev]
  | cons a r ih => rw [List.cons_append, ev, ih, ev, List.length_cons, pow_succ]; ring

theorem ev_rev_aux (hn : z ≠ 0) (r : List ℤ) :
    z * ev z r.reverse = z^r.length * ev z⁻¹ r := by
  induction r with
  | nil => simp [ev]
  | cons a r ih =>
    rw [List.reverse_cons, ev_append, mul_add, ih, List.length_cons, pow_succ, ev, ev, ev]
    rw [List.length_reverse]
    linear_combination -(z^r.length * ev z⁻¹ r) * mul_inv_cancel₀ hn

theorem ev_rev (hz : z^40 = 1) {r : List ℤ} (hr : r.length = 40) :
    ev z (rev r) = ev z⁻¹ r := by
  have hn : z ≠ 0 := fun e => by simp [e] at hz
  simp only [rev, ev, Int.cast_zero, zero_add, ev_rev_aux hn, hr, hz, one_mul]

theorem ev_packed (z : K) (r : List ℕ) : ev z (packed r) = -horner z r := by
  unfold packed
  induction r with
  | nil => simp [ev, horner]
  | cons a r ih => rw [List.map_cons, ev, ih, horner, Int.cast_neg, Int.cast_natCast]; ring

end Sample.Coeff


end TruthMines.BiquadraticDicksonK3
