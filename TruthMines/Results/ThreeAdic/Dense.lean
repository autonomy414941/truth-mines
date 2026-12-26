module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit

/-!
# Dense integer polynomials for height certificates

Coefficients are listed in increasing order. The checks use exact integer
arithmetic. Evaluation commutes with the list operations in every ring
used in the local and global estimates.
-/

@[expose] public section

namespace TruthMines.Results.ThreeAdic

namespace Dense

variable {R S : Type*} [CommRing R] [CommRing S]

def atPoint (x : R) : List ℤ → R
  | [] => 0
  | a :: t => a + x * atPoint x t

def mass : List ℤ → ℕ
  | [] => 0
  | a :: t => a.natAbs + mass t

def plus : List ℤ → List ℤ → List ℤ
  | [], t => t
  | s, [] => s
  | a :: s, b :: t => (a+b) :: plus s t

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: s, t => plus (t.map (a * ·)) (0 :: times s t)

def repeatFactor (s : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | i+1 => times s (repeatFactor s i)

def factors : List (List ℤ × ℕ) → List ℤ
  | [] => [1]
  | (s,i) :: t => times (repeatFactor s i) (factors t)

lemma map_atPoint (φ : R →+* S) (x : R) (s : List ℤ) :
    φ (atPoint x s) = atPoint (φ x) s := by
  induction s with
  | nil => simp [atPoint]
  | cons a t ih => simp only [atPoint, map_add, map_intCast, map_mul, ih]

lemma atPoint_plus (x : R) (s t : List ℤ) :
    atPoint x (plus s t) = atPoint x s + atPoint x t := by
  induction s generalizing t with
  | nil => simp [atPoint, plus]
  | cons a s ih =>
    cases t with
    | nil => simp [atPoint, plus]
    | cons b t =>
      rw [plus, atPoint, atPoint, atPoint, ih, Int.cast_add]
      ring

lemma atPoint_scale (x : R) (c : ℤ) (s : List ℤ) :
    atPoint x (s.map (c * ·)) = c * atPoint x s := by
  induction s with
  | nil => simp [atPoint]
  | cons a t ih =>
    rw [List.map_cons, atPoint, ih, atPoint, Int.cast_mul]
    ring

lemma atPoint_times (x : R) (s t : List ℤ) :
    atPoint x (times s t) = atPoint x s * atPoint x t := by
  induction s with
  | nil => simp [times, atPoint]
  | cons a s ih =>
    rw [times, atPoint_plus, atPoint_scale, atPoint, ih, atPoint, Int.cast_zero]
    ring

lemma atPoint_repeat (x : R) (s : List ℤ) (i : ℕ) :
    atPoint x (repeatFactor s i) = atPoint x s ^ i := by
  induction i with
  | zero => simp [repeatFactor, atPoint]
  | succ i ih => rw [repeatFactor, atPoint_times, ih, pow_succ']

lemma atPoint_factors (x : R) (s : List ℤ) (i : ℕ) (t : List (List ℤ × ℕ)) :
    atPoint x (factors ((s,i) :: t)) = atPoint x s ^ i * atPoint x (factors t) := by
  rw [factors, atPoint_times, atPoint_repeat]

end Dense

end TruthMines.Results.ThreeAdic
