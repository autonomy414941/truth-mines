import TruthMines.FourColor.Avoidance

/-!
# From one-dependent four-colorings to two-dependent three-colorings

For words w in the last three colors, take twice the slope of the weight
of an interval avoiding color 0 followed by w. Equivalently, this is the
limiting law seen from the left end of a word preceded by an increasingly
long 0-free stretch, conditioning on avoidance throughout both pieces.
-/

namespace TruthMines.FourColor
noncomputable section

def liftWord (w : List Tri) : List Color := w.map Fin.succ

/-- An explicit map of cylinder laws using only two probabilities per word. -/
def contract (p : List Color → ℝ) (w : List Tri) : ℝ :=
  2 ^ (w.length + 1) * (p (liftWord w) - 2 * p (0 :: liftWord w))

@[simp] theorem lift_avoids (w : List Tri) : (0 : Color) ∉ liftWord w := by
  simp [liftWord]

variable {p : List Color → ℝ}

private theorem sum_lift : (∑ i : Tri, letter p i.succ) = avoid p 0 := by
  rw [avoid, total, Fin.sum_univ_succ (letter p), add_sub_cancel_left]

namespace OneDependent

variable (h : OneDependent p)

theorem contract_eq (w : List Tri) :
    contract p w = 2 * h.val (edge p 0 * word p (liftWord w)) := by
  rw [edge, sub_mul, one_mul, map_sub, ← word_cons, h.val_word, h.val_word]
  simp only [contract, weight, liftWord, List.length_cons, List.length_map, pow_succ]
  ring

private theorem double_gap (i : Color) (X Y : Op p) :
    h.val (X * avoid p i * avoid p i * Y) =
      2 * h.val X * h.val (edge p i * Y) + 2 * h.val (X * edge p i) * h.val Y := by
  have e : X * avoid p i * avoid p i * Y =
      X * total p * (total p * Y) - X * total p * (letter p i * Y) -
        X * letter p i * total p * Y := by
    unfold avoid
    simp only [mul_sub, sub_mul, mul_assoc]
    rw [← mul_assoc (letter p i) (letter p i), letter_square]
    simp
    exact sub_right_comm _ _ _
  rw [e, map_sub, map_sub, h.split, h.split, h.split, h.split_left, edge,
    sub_mul, mul_sub, one_mul, mul_one, map_sub, map_sub]
  ring

include h

/-- The extra same-color boundary equality kills one term of the
two-site gap, giving exact independence. -/
theorem contract_law : TwoDependent (contract p) := by
  constructor
  · rw [h.contract_eq]
    change 2 * h.val (edge p 0 * 1) = 1
    rw [mul_one, h.edge_half]
    norm_num
  · intro w
    rw [h.contract_eq]
    exact mul_nonneg (by norm_num) (h.left_nonneg _ _)
  · intro u v i
    have e : liftWord (u ++ i :: i :: v) = liftWord u ++ i.succ :: i.succ :: liftWord v := by
      simp [liftWord]
    rw [h.contract_eq, e, word_append, word_cons, word_cons, ← mul_assoc (letter p i.succ),
      letter_square, zero_mul, mul_zero, mul_zero, map_zero, mul_zero]
  · intro v
    simp only [h.contract_eq, liftWord, List.map_cons, word_cons, ← mul_assoc,
      ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_lift, h.edge_left]
  · intro u
    simp only [h.contract_eq, liftWord, List.map_append, List.map_cons, List.map_nil,
      word_append, word_cons, word_nil, mul_one, ← mul_assoc, ← Finset.mul_sum,
      ← map_sum, sum_lift]
    have b := h.boundary 0 _ (lift_avoids u)
    rw [edge, mul_sub, mul_one, map_sub] at b
    rw [avoid, mul_sub, map_sub, h.split_right]
    unfold liftWord edge at *
    linarith
  · intro u v
    simp only [h.contract_eq, liftWord, List.map_append, List.map_cons, word_append,
      word_cons, ← mul_assoc, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_lift]
    have b := h.boundary 0 _ (lift_avoids u)
    unfold liftWord at b
    rw [h.double_gap, b]
    ring

end OneDependent
end
end TruthMines.FourColor
