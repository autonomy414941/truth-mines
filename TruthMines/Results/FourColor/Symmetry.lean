module

public import TruthMines.Results.FourColor.Alternation

/-!
# Every one-dependent four-coloring has Klein four symmetry

Read from right to left, expressing each letter as a linear combination
of a pair sum and a pair difference. Move sums to the left of the
differences. Whenever two neighboring differences are the same they
collapse to a signed square of a pair sum. Thus the differences that
survive alternate between the two pairs.
-/

@[expose] public section


namespace TruthMines.Results.FourColor

namespace Comparison
variable {p : List Color → ℝ} {q : Labeling} {h : OneDependent p} {n : ℕ}

private theorem from_pairs (X Y : Double p)
    (hD : ∀ t, test h (X * D p q t * Y) = 0)
    (hU : ∀ t, test h (X * U p q t * Y) = 0) (i : Color) :
    test h (X * atom p q i * Y) = 0 := by
  have e (t : Bool) :
      test h (X * atom p q (lo t) * Y) = 0 ∧ test h (X * atom p q (hi t) * Y) = 0 := by
    have d := hD t
    have u := hU t
    rw [D, mul_add, add_mul, map_add] at d
    rw [U, mul_sub, sub_mul, map_sub] at u
    constructor <;> linarith
  have cases_i : i = lo false ∨ i = hi false ∨ i = lo true ∨ i = hi true := by
    revert i
    decide
  rcases cases_i with rfl | rfl | rfl | rfl
  · exact (e false).1
  · exact (e false).2
  · exact (e true).1
  · exact (e true).2

private theorem Short.reduce (s : Short h q n) (w : List Color) (i t : Bool) (a m : ℕ)
    (hn : w.length + a + m = n) :
    test h (block p q w * D p q i ^ a * alt p q t m) = 0 := by
  induction w using List.reverseRecOn generalizing i t a m with
  | nil =>
    simpa using s.normal t i i a 0 m (by simp at hn; omega)
  | append_singleton w j ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    rw [block_append, block_cons, block_nil, mul_one, mul_assoc _ (_ ^ a)]
    apply from_pairs
    · intro u
      rw [← mul_assoc, s.powers ((Span.basic w).mul (spanD u))
        (spanAlt t m) i u a (by omega), mul_assoc (block p q w), ← pow_succ']
      exact ih u t (a+1) m (by omega)
    · intro u
      rw [← mul_assoc, s.powers ((Span.basic w).mul (spanU u))
        (spanAlt t m) i u a (by omega), ← commute_zero, mul_assoc]
      cases m with
      | zero =>
        rw [alt, mul_one]
        simpa only [alt, mul_one] using ih u u a 1 (by omega)
      | succ m =>
        by_cases e : t = u
        · subst t
          rw [alt, ← mul_assoc (U p q u), UU, neg_mul, mul_neg, map_neg, neg_eq_zero,
            ← mul_assoc, ← mul_assoc, mul_assoc (block p q w) (_ ^ a),
            ← pow_succ, mul_assoc (block p q w) (_ ^ _), ← pow_succ]
          exact ih u (!u) (a+2) m (by omega)
        · rw [Bool.eq_not_iff.mpr e, ← alt]
          exact ih u u a (m+2) (by omega)

theorem agree (h : OneDependent p) (q : Labeling) (w : List Color) :
    test h (block p q w) = 0 := by
  suffices e : ∀ n : ℕ, ∀ v : List Color, v.length = n → test h (block p q v) = 0 from
    e w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    have s : Short h q n := fun u hu => ih u.length hu u rfl
    simpa only [alt, pow_zero, mul_one] using s.reduce v false false 0 0 (by omega)

end Comparison

variable {p : List Color → ℝ}

/-- Invariance under the permutation swapping q(0) with q(1) and q(2)
with q(3), for every enumeration q of the four colors. -/
theorem OneDependent.double_swap (h : OneDependent p) (q : Labeling) (w : List Color) :
    p (w.map q) = p (w.map (flipPairs q)) := by
  have e := Comparison.agree h q w
  change h.val (word p (w.map q)) - h.val (word p (w.map (flipPairs q))) = 0 at e
  rw [sub_eq_zero, h.val_word, h.val_word, weight, weight,
    List.length_map, List.length_map] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) e

end TruthMines.Results.FourColor
