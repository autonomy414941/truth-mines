module

public import TruthMines.Results.BlackwellConverse.Protocols
import Mathlib.Algebra.BigOperators.Field

/-!
# Exponential converse from the three bounds

On correct decodings combine the two Kraft sums for each message by
convexity of the exponential. Combine these two bounds with the moment
bound using weights proportional to `δ, δ, 1`. Every log loss then cancels.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Converse

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {w cap δ : ℝ} {n : ℕ}

private def credit (w : ℝ) (a g : A) (x y : ℝ) : ℝ :=
  if g = a then exp (log (Fintype.card A) - (w*x + (1-w)*y)) else 0

omit [Nonempty A] in
private theorem credit_nonneg (w : ℝ) (a g : A) (x y : ℝ) : 0 ≤ credit w a g x y := by
  unfold credit
  split <;> positivity

private theorem credit_avg (hw : 0 ≤ w) (hw' : w ≤ 1) {g : A → A} {x y : A → ℝ}
    (hx : Fits univ g x) (hy : Fits univ g y) :
    avg (fun a ↦ credit w a (g a) (x a) (y a)) ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h (a : A) : credit w a (g a) (x a) (y a) ≤
      Fintype.card A * (w * kept a (g a) (x a) + (1-w) * kept a (g a) (y a)) := by
    unfold credit kept
    split
    · rw [sub_eq_add_neg, exp_add, exp_log hn, show -(w*x a + (1-w)*y a) =
        w * -x a + (1-w) * -y a by ring]
      exact mul_le_mul_of_nonneg_left (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
        hw (sub_nonneg.mpr hw') (by ring)) hn.le
    · simp
  rw [Fintype.expect_eq_sum_div_card]
  rw [div_le_iff₀ hn, one_mul]
  apply (sum_le_sum (s := univ) (fun a _ ↦ h a)).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  apply mul_le_of_le_one_right hn.le
  unfold Fits at hx hy
  linarith [mul_le_mul_of_nonneg_left hx hw, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hw')]

private theorem tangent (r z : ℝ) : exp r * (z - r + 1) ≤ exp z := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (z-r)) (exp_pos r).le).trans_eq ?_
  rw [← exp_add, add_sub_cancel]

private theorem combine (hd : 0 ≤ δ) (r u v z : ℝ)
    (h : δ * (u + v) + z = r * (1 + 2 * δ)) :
    exp r * (1 + 2 * δ) ≤ δ * exp u + δ * exp v + exp z := by
  calc
    _ = δ * (exp r * (u - r + 1)) + δ * (exp r * (v - r + 1)) +
        exp r * (z - r + 1) := by linear_combination -exp r * h
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (tangent r u) hd)
      (mul_le_mul_of_nonneg_left (tangent r v) hd)) (tangent r z)

private theorem average_moment {S : Ledger A B} {T : Ledger B A}
    (hm : Moment w cap δ n (fun _ ↦ ()) (fun _ ↦ ()) S T) :
    avg (fun a ↦ avg (fun b ↦ exp (δ * loss w S T a b - n * cumulant cap δ))) ≤ 1 := by
  have ha : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have h := hm () ()
  simp [group] at h
  simp only [Fintype.expect_eq_sum_div_card, exp_sub, ← sum_div]
  rw [div_le_iff₀ ha, div_le_iff₀ hb, div_le_iff₀ (exp_pos _), one_mul]
  exact h

omit [Nonempty A] [Nonempty B] in
private theorem single (hd : 0 ≤ δ) (S : Ledger A B) (T : Ledger B A)
    (f : A → B → B) (g : A → B → A) (a : A) (b : B) (r c : ℝ)
    (hr : δ * (log (Fintype.card A) + log (Fintype.card B)) - c = r * (1 + 2 * δ)) :
    exp r * (1 + 2 * δ) * (1 - ind (f a b ≠ b ∨ g a b ≠ a)) ≤
      δ * credit w a (g a b) (S.own a b) (T.recv b a) +
      δ * credit w b (f a b) (T.own b a) (S.recv a b) + exp (δ * loss w S T a b - c) := by
  by_cases he : f a b ≠ b ∨ g a b ≠ a
  · rw [ind_true he, sub_self, mul_zero]
    exact add_nonneg (add_nonneg (mul_nonneg hd (credit_nonneg ..))
      (mul_nonneg hd (credit_nonneg ..))) (exp_pos _).le
  rw [ind_false he, sub_zero, mul_one]
  push Not at he
  rw [credit, ite_eq_left he.2, credit, ite_eq_left he.1]
  apply combine hd
  unfold loss
  linear_combination hr

/-- Finite-block converse for arbitrary nonempty finite message alphabets.
Both decoders must be correct for success. Logarithms are natural. -/
theorem success_bound (rule : Rule w cap) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hd : 0 ≤ δ) (hd' : 16 * δ ≤ 1) {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) :
    1 - error f g ≤ exp ((n * cumulant cap δ -
      δ * (log (Fintype.card A) + log (Fintype.card B))) / (1 + 2 * δ)) := by
  obtain ⟨S, T, hs, ht, hm⟩ := ledgers rule hw hw' hd hd' talk (fun _ ↦ ()) (fun _ ↦ ())
  have ha (b : B) :
      avg (fun a ↦ credit w a (g a b) (S.own a b) (T.recv b a)) ≤ 1 :=
    credit_avg hw hw' (by simpa [group] using hs.1 b ()) (hs.2 b)
  have hb (a : A) :
      avg (fun b ↦ credit w b (f a b) (T.own b a) (S.recv a b)) ≤ 1 :=
    credit_avg hw hw' (by simpa [group] using ht.1 a ()) (ht.2 a)
  have ha' := avg_mono ha
  have hb' := avg_mono hb
  rw [avg_const, avg_comm] at ha'
  rw [avg_const] at hb'
  let c := n * cumulant cap δ
  let m := log (Fintype.card A) + log (Fintype.card B)
  let r := (δ * m - c) / (1 + 2 * δ)
  have hp : 0 < 1 + 2 * δ := by positivity
  have hr : δ * m - c = r * (1 + 2 * δ) := (div_mul_cancel₀ _ hp.ne').symm
  have h := avg_mono (fun a ↦ avg_mono (fun b ↦ single (w := w) hd S T f g a b r c hr))
  simp only [avg_add, avg_const_mul, avg_sub, avg_const] at h
  change exp r * (1 + 2 * δ) * (1 - error f g) ≤ _ at h
  have hv : exp r * (1 + 2 * δ) * (1 - error f g) ≤ 1 + 2 * δ := by
    refine h.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha' hd)
      (mul_le_mul_of_nonneg_left hb' hd)) (average_moment hm)).trans_eq ?_)
    ring
  change 1 - error f g ≤ exp ((c - δ * m) / (1 + 2 * δ))
  rw [← neg_sub (δ * m) c, neg_div, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul]
  convert hv using 1
  ring

end TruthMines.BMC.Converse
