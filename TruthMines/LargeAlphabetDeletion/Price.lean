module

public import TruthMines.LargeAlphabetDeletion.Ambiguity

/-!
# A two-lag upper bound for deletion ambiguity

For a fixed letter let p and r be its probabilities at the first two places
of the remaining trace. The second probability pays for the logarithmic
cost of a small first probability. Both statistics become observable
equality tests in the output when the current letter survives.
-/

@[expose] public section

namespace TruthMines.LargeAlphabetDeletion

noncomputable section

open Finset Real

variable {q n : ℕ} {d : ℝ}

/-- Match the letter at the indicated place, counting from zero.
A missing position contributes zero. -/
def hit (a : Fin q) (i : ℕ) (y : Word q) : ℝ :=
  if y[i]? = some a then 1 else 0

def prob (d : ℝ) (a : Fin q) (i : ℕ) (x : Word q) : ℝ :=
  avg d x (hit a i)

lemma prob_nonneg (hd : 0 < d) (hd' : d < 1) (a : Fin q) (i : ℕ) (x : Word q) :
    0 ≤ prob d a i x := by
  apply sum_nonneg
  intro y _
  exact mul_nonneg (channel_nonneg hd hd' x y) (by unfold hit; split <;> norm_num)

lemma prob_le_one (hd : 0 < d) (hd' : d < 1) (a : Fin q) (i : ℕ) (x : Word q) :
    prob d a i x ≤ 1 := by
  apply le_trans _ (channel_sum (d := d) x).le
  apply sum_le_sum
  intro y _
  unfold hit
  split
  · simp
  simpa using channel_nonneg hd hd' x y

lemma prob_first (a b : Fin q) (x : Word q) :
    prob d a 0 (b :: x) = d * prob d a 0 x + if b = a then 1-d else 0 := by
  unfold prob
  rw [avg_cons]
  simp only [hit, List.getElem?_cons_zero, Option.some.injEq, avg_const]
  split <;> simp

lemma prob_second (a b : Fin q) (x : Word q) :
    prob d a 1 (b :: x) = d * prob d a 1 x + (1-d)*prob d a 0 x := by
  unfold prob
  rw [avg_cons]
  rfl

lemma prob_first_sum (a : Fin q) (x : Word q) :
    prob d a 0 x = ∑ y ∈ traces q x.length, channel d x (a::y) := by
  unfold prob
  rw [avg_extend (Nat.le_succ x.length), traces_sum]
  simp only [hit, List.getElem?_nil, reduceCtorEq, List.getElem?_cons_zero,
    Option.some.injEq, ite_false, mul_zero, zero_add, mul_ite, mul_one, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, ite_true]

/-- Pooling over all suffixes is an upper bound because mix is superadditive. -/
lemma loss_le (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    loss d a x ≤ mix (d*prob d a 0 x) (1-d) := by
  unfold loss
  apply (mix_sum_le _ _ _ (fun y => mul_nonneg hd.le (channel_nonneg hd hd' x (a::y)))
    (fun y => mul_nonneg (sub_nonneg.mpr hd'.le) (channel_nonneg hd hd' x y))).trans
  rw [← mul_sum, ← mul_sum, channel_sum, mul_one, prob_first_sum]

/-- A two-coordinate invariant for the first two positions of the trace. -/
lemma prob_log (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    phi (prob d a 0 x) ≥ prob d a 0 x * log (1-d) +
      (d * log d / (1-d)) * prob d a 1 x := by
  have hs := sub_pos.mpr hd'
  have e : d * log d / (1-d) * (1-d) = d * log d := div_mul_cancel₀ _ hs.ne'
  induction x with
  | nil => simp [prob, hit]
  | cons b x ih =>
    rw [prob_first, prob_second]
    set p := prob d a 0 x
    set r := prob d a 1 x
    have nonneg := prob_nonneg hd hd' a 0 x
    have basic : phi (d*p + (if b = a then 1-d else 0)) ≥
        phi (d*p) + (if b = a then 1-d else 0) * log (1-d) := by
      split
      · have u := mix_nonneg (mul_nonneg hd.le nonneg) hs.le
        unfold mix at u
        linarith [show phi (1-d) = (1-d)*log (1-d) from rfl]
      simp
    apply basic.trans'
    rw [phi_mul, show phi d = d * log d from rfl]
    linarith only [mul_le_mul_of_nonneg_left ih hd.le, congrArg (p * ·) e]

/-- Prices (in nats) per equal pair at output distances one and two. -/
def priceOne (d : ℝ) : ℝ := d * (1 - log d - log (1-d)) / (1-d)
def priceTwo (d : ℝ) : ℝ := -(d*d*log d) / (1-d)^2

lemma priceOne_nonneg (hd : 0 < d) (hd' : d < 1) : 0 ≤ priceOne d := by
  have hs := sub_pos.mpr hd'
  have e1 := log_nonpos hd.le hd'.le
  have e2 := log_nonpos hs.le (show 1-d ≤ 1 by linarith)
  exact div_nonneg (mul_nonneg hd.le (by linarith)) hs.le

lemma priceTwo_nonneg (hd : 0 < d) (hd' : d < 1) : 0 ≤ priceTwo d := by
  have hs := sub_pos.mpr hd'
  exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hd.le hd.le) (log_nonpos hd.le hd'.le))) (sq_nonneg _)

lemma mix_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : a + b ≤ 1) :
    mix a b ≤ a - phi a := by
  have h := log_loss hb.le (add_pos_of_nonneg_of_pos ha hb)
  have e := mul_nonpos_of_nonneg_of_nonpos ha (log_nonpos (by linarith) hs)
  rw [mix_eq, phi]
  linarith

theorem loss_price (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    loss d a x ≤ (1-d) * (priceOne d * prob d a 0 x + priceTwo d * prob d a 1 x) := by
  have p := prob_nonneg hd hd' a 0 x
  have hs := sub_pos.mpr hd'
  apply (loss_le hd hd' a x).trans
  apply (mix_le (mul_nonneg hd.le p) hs (by
    linarith [mul_le_mul_of_nonneg_left (prob_le_one hd hd' a 0 x) hd.le])).trans
  rw [phi_mul, show phi d = d * log d from rfl]
  have e := prob_log hd hd' a x
  calc
    _ ≤ d * prob d a 0 x -
        (d * (prob d a 0 x * log (1-d) + d*log d/(1-d)*prob d a 1 x) +
        prob d a 0 x * (d*log d)) := by gcongr
    _ = _ := by
      unfold priceOne priceTwo
      field_simp
      ring

end

end TruthMines.LargeAlphabetDeletion
