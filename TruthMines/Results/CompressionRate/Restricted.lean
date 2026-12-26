module

public import TruthMines.Results.CompressionRate.Margin

/-!
# Accounting for designated messages

A fixed fraction of the weight can be handled by the ordinary one-block
estimate. Constant predictions supply a lower bound for the rest. The
resulting loss can be made arbitrarily small at unforced positions.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {F : Finset (Finset X)} {a c t M η : ℝ}

/-- The factor on a required position may depend on the class and price
bound. Only a bounded number of positions will pay for it. -/
def charge (c η K : ℝ) (s : Obs F) (p : Option (Finset X)) : ℝ :=
  bonus c s - η - if p = none then 0 else K

private theorem fixed_predictions (ht : 0 ≤ t) (htM : t ≤ M)
    (s : Obs F) (p : Option (Finset X)) (hp : ∃ T ⊆ s.1, Allowed p T) :
    exp (-M * Fintype.card X) ≤ ∑ g : Finset X, allowedScore t s p (fun _ => g) := by
  obtain ⟨T, hs, ha⟩ := hp
  apply le_trans _ (single_le_sum (fun _ _ => allowedScore_nonneg _ _ _ _)
    (mem_univ s.2.val))
  have hh : Accept s p T s.2.val := ⟨⟨hs, rfl⟩, ha⟩
  unfold allowedScore
  apply le_trans _ (single_le_sum
    (f := fun u => if Accept s p u s.2.val then exp (-t * u.card) else 0)
    (fun _ _ => by split <;> positivity) (mem_univ T))
  rw [ite_eq_left hh, neg_mul, neg_mul]
  exact exp_le_exp.2 (neg_le_neg (mul_le_mul htM
    (by exact_mod_cast card_le_univ T) (Nat.cast_nonneg _) (ht.trans htM)))

private theorem response_floor (ht : 0 ≤ t) (htM : t ≤ M)
    (s : Z → Obs F) (p : Z → Option (Finset X)) (hp : ∀ z, ∃ T ⊆ (s z).1, Allowed (p z) T)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (v : ℝ)
    (best : ∀ D, ∑ z, w z * allowedScore t (s z) (p z) D ≤ v) :
    exp (-M * Fintype.card X) * (∑ z, w z) ≤ Fintype.card (Finset X) * v := by
  rw [mul_sum]
  calc
    _ ≤ ∑ z, w z * ∑ g : Finset X, allowedScore t (s z) (p z) (fun _ => g) := by
      apply sum_le_sum
      intro z _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (fixed_predictions ht htM _ _ (hp z)) (hw z)
    _ = ∑ g : Finset X, ∑ z, w z * allowedScore t (s z) (p z) (fun _ => g) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ : Finset X, v := sum_le_sum fun _ _ => best _
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

/-- Choose a finite penalty K so the forced positions consume only
the fraction 1 − exp(−η) of the available bound. -/
theorem exists_charge (X : Type*) [Fintype X] (c M : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧
      exp (c - K) * Fintype.card (Finset X) ≤ (1 - exp (-η)) * exp (-M * Fintype.card X) := by
  let N := (Fintype.card (Finset X) : ℝ)
  let A := (1 - exp (-η)) * exp (-M * Fintype.card X)
  have hn : 0 < N := by unfold N; positivity
  have ha : 0 < A := mul_pos (sub_pos.2 (exp_lt_one_iff.2 (by linarith))) (exp_pos _)
  let K := max 0 (c - log (A / N))
  refine ⟨K, le_max_left _ _, ?_⟩
  change exp (c - K) * N ≤ A
  rw [← le_div_iff₀ hn, ← le_log_iff_exp_le (div_pos ha hn)]
  exact sub_le_comm.2 (le_max_right _ _)

/-- The weighted one-block estimate, with an arbitrary legal requirement
for each input. A single decoder works for the given weighting. -/
theorem Margin.restricted (h : Margin F a c) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hη : 0 < η) (ht : 0 ≤ t) (htM : t ≤ M) {K : ℝ}
    (hk : exp (c - K) * Fintype.card (Finset X) ≤
      (1 - exp (-η)) * exp (-M * Fintype.card X))
    (s : Z → Obs F) (p : Z → Option (Finset X)) (hp : ∀ z, ∃ T ⊆ (s z).1, Allowed (p z) T)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ D, ∑ z, w z * exp (-t * a + charge c η K (s z) (p z)) ≤
      ∑ z, w z * allowedScore t (s z) (p z) D := by
  classical
  let V := fun D => ∑ z, w z * allowedScore t (s z) (p z) D
  obtain ⟨D, _, hd⟩ := univ.exists_max_image V univ_nonempty
  have best (D') : V D' ≤ V D := hd D' (mem_univ _)
  obtain ⟨A, hA⟩ := h.unforced ht s p w hw
  have low := response_floor ht htM s p hp w hw (V D) best
  have he : 0 ≤ 1 - exp (-η) := sub_nonneg.2 (exp_le_one_iff.2 (by linarith))
  have part : exp (c - K) * (∑ z, w z) ≤ (1 - exp (-η)) * V D := by
    have hn : 0 < (Fintype.card (Finset X) : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hn
    rw [← mul_assoc, mul_comm _ (exp _), mul_left_comm (Fintype.card (Finset X) : ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => hw _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low he
  refine ⟨D, ?_⟩
  apply le_trans _ (b := exp (-η) * V D + (1 - exp (-η)) * V D) (by change _ ≤ V D; linarith)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left
    (hA.trans (best A)) (exp_pos (-η)).le) part)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hz : p z = none
  · rw [charge, ite_eq_left hz, ite_eq_left hz, sub_zero, ← add_sub_assoc, sub_eq_add_neg, exp_add]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le (hw z))
    exact le_of_eq (by ring)
  · rw [charge, ite_eq_right hz, ite_eq_right hz, mul_zero, zero_add, mul_comm (exp (c - K))]
    apply mul_le_mul_of_nonneg_left _ (hw z)
    exact exp_le_exp.2 (by nlinarith [bonus_le hc (s z)])

end

end TruthMines.Results.CompressionRate
