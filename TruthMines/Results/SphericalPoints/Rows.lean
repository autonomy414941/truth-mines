module

public import TruthMines.Results.SphericalPoints.Table
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous polynomials from the integer recurrence
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints.Table

variable {R : Type*} [CommRing R]

lemma lengths (n j k : ℤ) (d : ℕ) :
    (rows n j k d).1.length = d ∧ (rows n j k d).2.length = d+1 := by
  induction d with
  | zero => simp [rows]
  | succ d ih => simp [rows, next, ih.2]

lemma last_zero (v : List ℤ) (d : ℕ) (h : v.length = d) : atIdx v d = 0 := by
  subst d
  simp [atIdx]

def value (a b : R) (d : ℕ) (v : List ℤ) :=
  ∑ i ∈ range (d+1), (atIdx v i : R)*a^i*b^(d-i)

def Q (n j k : ℕ) (a b : R) (d : ℕ) :=
  value a b d (rows n j k d).2

lemma Q_zero (n j k : ℕ) (a b : R) : Q n j k a b 0 = 1 := by
  simp [Q, value, rows, atIdx]

lemma Q_stop {n j k : ℕ} (a b : R) (h : Stops n j k) : Q n j k a b (n+1) = 0 := by
  unfold Q value
  rw [show (rows n j k (n+1)).2 = _ from h]
  apply sum_eq_zero
  intro i hi
  simp [atIdx, mem_range.mp hi]

private def low (n j k d : ℕ) (v : List ℤ) (i : ℕ) : ℤ :=
  ((n+(j : ℤ)-2)*i-k*(d-(i : ℤ))) * atIdx v i

private def high (n j k d : ℕ) (v : List ℤ) (i : ℕ) : ℤ :=
  ((n+(k : ℤ)-2)*(d-(i : ℤ))-j*i) * atIdx v i

private def rest (n j k d : ℕ) (u v : List ℤ) (i : ℕ) : ℤ :=
  high n j k d v i - (n-1 : ℤ)*d*(n-d+1 : ℤ)*atIdx u i

private lemma split (n j k d : ℕ) (a b : R) (u v : List ℤ) (hv : v.length = d+1) :
    value a b (d+1) (next n j k d u v) =
    ∑ i ∈ range (d+1), ((low n j k d v i : R)*b + (rest n j k d u v i : R)*a)*
      a^i*b^(d-i) := by
  let f (i : ℕ) := (low n j k d v i : R)*a^i*b^(d+1-i)
  let g (i : ℕ) := (match i with | 0 => 0 | h+1 => (rest n j k d u v h : R))*a^i*b^(d+1-i)
  have he : value a b (d+1) (next n j k d u v) =
      ∑ i ∈ range (d+2), (f i+g i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    cases i <;> simp only [f, g, low, rest, high, next, atIdx, List.getElem?_ofFn,
      dite_eq_left hi', Option.getD_some, Int.cast_add, add_mul, add_zero, zero_mul]
  rw [he, sum_add_distrib, sum_range_succ, sum_range_succ' g]
  have hf : f (d+1) = 0 := by simp [f, low, last_zero v (d+1) hv]
  have hg : g 0 = 0 := by simp [g]
  rw [hf, hg, add_zero, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  dsimp [f, g]
  rw [show d+1-i=d-i+1 by omega, show d+1-(i+1)=d-i by omega, pow_succ, pow_succ]
  ring

private lemma shift (a b : R) (d : ℕ) (u : List ℤ) (hu : u.length = d) :
    ∑ i ∈ range (d+1), (atIdx u i : R)*a^i*b^(d-i) =
      b*value a b (d-1) u := by
  cases d with
  | zero => simp [value, last_zero u 0 hu]
  | succ d =>
    rw [sum_range_succ, last_zero u _ hu]
    simp only [Int.cast_zero, zero_mul, add_zero, value, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show d+1-i=d-i+1 by omega, pow_succ]
    ring

private lemma pow_log (D : Derivation ℤ R R) {x y : R} (h : D x = x*y) (i : ℕ) :
    D (x^i) = i*y*x^i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [D.leibniz_pow, h, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
    ring

lemma step (D : Derivation ℤ R R) (n j k : ℕ) (L a b : R)
    (ha : D a = a*(-2*L - j*a + (n+(j : R)-2)*b))
    (hb : D b = b*(-2*L - k*b + (n+(k : R)-2)*a)) (d : ℕ) :
    Q n j k a b (d+1) =
      D (Q n j k a b d) + 2*d*L*Q n j k a b d -
      (n-1 : R)*a*b*d*(n-d+1 : R)*Q n j k a b (d-1) := by
  let u := (rows n j k d).1
  let v := (rows n j k d).2
  obtain ⟨hu,hv⟩ := lengths n j k d
  have he : (d : R)*Q n j k a b (d-1) = d*value a b (d-1) u := by
    cases d with
    | zero => simp
    | succ d => simp [u, rows, Q]
  have hs : (n-1 : R)*a*b*d*(n-d+1 : R)*Q n j k a b (d-1) =
      (n-1 : R)*a*d*(n-d+1 : R)*(b*value a b (d-1) u) := by
    linear_combination ((n-1 : R)*a*b*(n-d+1 : R)) * he
  rw [hs, ← shift a b d u hu]
  change value a b (d+1) (next n j k d u v) =
    D (value a b d v) + 2*d*L*value a b d v - _
  rw [split n j k d a b u v hv]
  simp only [value, map_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [D.leibniz, D.leibniz, pow_log D ha, pow_log D hb, D.map_intCast]
  simp only [smul_eq_mul, low, rest, high, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Nat.cast_sub hi']
  ring

end SphericalPoints.Table
