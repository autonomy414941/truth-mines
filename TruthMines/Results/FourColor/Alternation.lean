module

public import TruthMines.Results.FourColor.Signs

/-!
# Alternating products of differences

An even number of differences has the same sign in both labelings.
With an odd number the first and last differences are of the same type.
Move them out to the endpoints and replace them by sums. This reduces
the number of differences by two. With just one difference left, the
two-pair balance theorem applies.
-/

@[expose] public section


namespace TruthMines.Results.FourColor.Comparison
noncomputable section

def alt (p : List Color → ℝ) (q : Labeling) : Bool → ℕ → Double p
  | _, 0 => 1
  | t, m+1 => U p q t * alt p q (!t) m

variable {p : List Color → ℝ} {q : Labeling} {h : OneDependent p} {n : ℕ}

theorem spanAlt (t : Bool) (m : ℕ) : Span p q m (alt p q t m) := by
  induction m generalizing t with
  | zero => exact .one
  | succ m ih =>
    rw [alt, Nat.add_comm]
    exact (spanU t).mul (ih _)

private theorem even_alt (t : Bool) (k : ℕ) :
    (alt p q t (2*k)).2 = (alt p q t (2*k)).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, alt, alt, Bool.not_not]
    simp only [U_eq, Prod.fst_mul, Prod.snd_mul, ih, neg_mul, mul_neg, neg_neg]

private theorem wrap_alt (t : Bool) (k : ℕ) :
    alt p q t (2*k+3) = U p q t * alt p q (!t) (2*k+1) * U p q t := by
  induction k with
  | zero => simp [alt, mul_assoc]
  | succ k ih =>
    rw [Nat.mul_succ, show 2*k+2+3 = (2*k+3)+2 by omega, alt, alt, Bool.not_not,
      ih]
    simp only [alt, Bool.not_not, mul_assoc]

private theorem Short.match_sides (s : Short h q n) (i j t : Bool) (a b m : ℕ)
    (hn : a+m+b = n) :
    test h (D p q i ^ a * alt p q t m * D p q j ^ b) = 0 ↔
      test h (D p q t ^ a * alt p q t m * D p q t ^ b) = 0 := by
  have l := s.powers .one ((spanAlt t m).mul ((spanD j).pow b)) i t a (by omega)
  have r := s.powers (((spanD t).pow a).mul (spanAlt t m)) .one j t b (by omega)
  simpa only [one_mul, mul_one, mul_assoc] using (by
    simp only [one_mul, mul_one, mul_assoc] at l r
    exact l.trans r : test h (D p q i ^ a * (alt p q t m * D p q j ^ b)) = 0 ↔ _)

private theorem one_diff (t : Bool) (a b : ℕ) :
    test h (D p q t ^ a * U p q t * D p q t ^ b) = 0 := by
  have c := commute_zero (h := h) (q := q) 1 (D p q t ^ b) t a
  simp only [one_mul] at c
  rw [c, mul_assoc, ← pow_add, U_eq, D_eq, Prod.pow_mk, Prod.mk_mul_mk, neg_mul]
  change h.val _ - h.val (-_) = 0
  rw [map_neg, h.balanced, neg_zero, sub_zero]

private theorem Short.odd_normal (s : Short h q n) (t i j : Bool) (a b k : ℕ)
    (hn : a+(2*k+1)+b = n) :
    test h (D p q i ^ a * alt p q t (2*k+1) * D p q j ^ b) = 0 := by
  induction k generalizing t i j a b with
  | zero =>
    rw [s.match_sides i j t a b _ hn]
    simpa only [alt, mul_one] using one_diff (p := p) (h := h) (q := q) t a b
  | succ k ih =>
    rw [s.match_sides i j t a b _ hn, Nat.mul_succ, wrap_alt]
    let W := alt p q (!t) (2*k+1)
    have l := commute_zero (h := h) (q := q) 1 (W * (U p q t * D p q t ^ b)) t a
    have r := commute_zero (h := h) (q := q) (U p q t * D p q t ^ a * W) 1 t b
    have z := s.ends ((((spanD t).pow a).mul (spanAlt (!t) (2*k+1))).mul
      ((spanD t).pow b)) (by omega) t
    have e := ih (!t) t t (a+1) (b+1) (by omega)
    rw [pow_succ', pow_succ _ b] at e
    simp only [W, one_mul, mul_one, mul_assoc] at l r z e ⊢
    rw [l, ← r, z, e, neg_zero]

theorem Short.normal (s : Short h q n) (t i j : Bool) (a b m : ℕ)
    (hn : a+m+b = n) :
    test h (D p q i ^ a * alt p q t m * D p q j ^ b) = 0 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show m = 2*k by omega, D_eq, D_eq j, Prod.pow_mk, Prod.pow_mk]
    change h.val _ - h.val _ = 0
    simp only [Prod.fst_mul, Prod.snd_mul, even_alt, sub_self]
  · subst m
    exact s.odd_normal t i j a b k hn

end
end TruthMines.Results.FourColor.Comparison
