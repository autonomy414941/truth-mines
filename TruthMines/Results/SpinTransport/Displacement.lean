module

public import TruthMines.Results.SpinTransport.Profile
public import TruthMines.Results.SpinTransport.Decay

/-!
# Grouping spin correlations by displacement

The two possible directions have identical weights because the same profile
is tested on both sides. No sign assumption on the correlations is used.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {t : ℝ}

private def diagPart (t : ℝ) (d i j : ℕ) :=
  (if i = d+j then (1:ℝ) else 0) * bulk t d 0 +
  (if j = d+i then (1:ℝ) else 0) * (if d = 0 then 0 else bulk t 0 d)

private lemma diag_sum (ht : 0 ≤ t) (i j : ℕ) :
    HasSum (fun d => diagPart t d i j) (bulk t i j) := by
  let d := i-j + (j-i)
  have he : diagPart t d i j = bulk t i j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have h := bulk_translate ht i 0 d
      rw [Nat.add_zero, show i+d = j by unfold d; omega] at h
      simp only [diagPart, ite_eq_right (show ¬i = d+j by omega),
        ite_eq_left (show j = d+i by unfold d; omega), ite_eq_right (show d ≠ 0 by unfold d; omega)]
      simp [h]
    · subst j
      have h := bulk_translate ht i 0 0
      simpa [d, diagPart] using h.symm
    · have h := bulk_translate ht j d 0
      rw [Nat.add_zero, show j+d = i by unfold d; omega] at h
      simp [diagPart, show i = d+j by unfold d; omega, show ¬j = d+(d+j) by unfold d; omega, ← h]
  rw [← he]
  exact hasSum_single d (by
    intro k hk
    simp [diagPart, show ¬i = k+j by unfold d at hk; omega,
      show ¬j = k+i by unfold d at hk; omega])

private lemma reverse_sum (k l : ℕ) (f : ℕ → ℕ → ℝ) :
    evaluate k l (fun i j => f j i) = evaluate k l f := by
  unfold evaluate
  simp_rw [← Finset.sum_product' (range k) (range l)]
  rw [sum_comm]

private lemma diag_weight (k l d : ℕ) (t : ℝ) :
    evaluate k l (diagPart t d) = weight k l d * shell t d := by
  let f (i j : ℕ) : ℝ := if i = d+j then 1 else 0
  have he : evaluate k l (diagPart t d) =
      evaluate k l f * bulk t d 0 +
        evaluate k l (fun i j => f j i) * (if d = 0 then 0 else bulk t 0 d) := by
    simp only [evaluate, diagPart, f, sum_add_distrib, sum_mul]
  rw [he, reverse_sum k l f, ← mul_add, shell]
  by_cases hd : d = 0
  · subst d
    simp only [↓reduceIte, add_zero]
    rfl
  · rw [ite_eq_right hd, ite_eq_right hd]
    rfl

theorem profile_sum (ht : 0 ≤ t) (k l : ℕ) :
    HasSum (fun d => weight k l d * shell t d) (evaluate k l (bulk t)) := by
  simp_rw [← diag_weight]
  unfold evaluate
  refine hasSum_sum fun i _ => hasSum_sum fun u _ =>
    hasSum_sum fun j _ => hasSum_sum fun v _ => diag_sum ht _ _

end TruthMines.Results.SpinTransport
