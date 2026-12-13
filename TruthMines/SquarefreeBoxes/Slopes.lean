import TruthMines.SquarefreeBoxes.Differences

/-! # The polynomial chart at a prime of good reduction -/

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

noncomputable section
namespace SquarefreeBoxes

variable {σ ι : Type} [Fintype σ] [Fintype ι]
  {p : Poly σ} {c : σ} {x : σ ⊕ ι → ℕ} {b : ℕ} {g : ι → ℕ}

lemma Sample.identity (h : Sample p c x b g) (v : FinPlace ℚ) :
    0 ≤ gain (family p c (some (fun _ => false))) (point x) v.place := by
  let a : Option (ι → Bool) := some (fun _ => false)
  let f := chart (family p c a) (point x)
  have he (j) : f j = (x j : ℚ) := by
    cases j with
    | inl => rfl
    | inr j => simp [f, chart, a, family, point_X]
  have hl : log (v.abv (jac (family p c a) (point x))) =
      ∑ j, ord v.place (x j) := by
    change log (v.place.abv _) = _
    rw [(h.smooth a).log_jac, Fintype.sum_sum_type]
    simp [a, family, point_X, Polynomial.derivative_X, value_one, ord_one, point]
  change 0 ≤ log (v.abv (jac (family p c a) (point x))) - penalty v.place f
  rw [hl, sub_nonneg]
  by_cases hu : ∀ i, v.place.abv (f i) = 1
  · rw [penalty_of_unit hu]
    exact sum_nonneg fun _ _ => ord_nat v _
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  rw [he] at hi
  exact (penalty_le _ _).trans ((step_le_ord v (h.pos i) hi).trans
    (single_le_sum (f := fun j => ord v.place (x j)) (fun _ _ => ord_nat v _) (mem_univ i)))

omit [Fintype σ] [Fintype ι] in
lemma Sample.test (h : Sample p c x b g) (v : FinPlace ℚ)
    (s : ι → Bool) (hs : ∀ i, s i = true ↔ v.abv (g i) ≠ 1) (j : ι) :
    let q := family p c (some s) j
    2 * ord v.place (g j) ≤ ord v.place (value q (point x) j) -
      ord v.place (value (Polynomial.derivative q) (point x) j) := by
  simp only [family, hs j]
  by_cases hn : v.abv (g j) = 1
  · simp [hn, point_X, Polynomial.derivative_X, value_one, ord_one, ord_unit hn, ord_nat]
  · rw [ite_eq_left hn, point_value, point_deriv]
    have hu := unit_coprime v (h.hit j).slope hn
    have hu' : ord v.place
        ((Polynomial.derivative (fibre p (x ∘ Sum.inl))).eval (x (.inr j) : ℤ) : ℤ) = 0 := by
      unfold ord
      rw [show v.place.abv = v.abv from rfl, hu, log_one, neg_zero]
    rw [hu', sub_zero]
    exact ord_square v (h.hit j).ne (h.hit j).dvd

lemma Sample.private_gain (h : Sample p c x b g) (v : FinPlace ℚ) :
    ∃ a, ∑ j, ord v.place (g j) ≤ gain (family p c a) (point x) v.place := by
  classical
  by_cases hu : ∀ i, v.abv (g i) = 1
  · refine ⟨some (fun _ => false), ?_⟩
    rw [sum_eq_zero (fun j _ => ord_unit (hu j))]
    exact h.identity v
  push Not at hu
  obtain ⟨j, hj⟩ := hu
  let s (i : ι) := decide (v.abv (g i) ≠ 1)
  have hs : ∀ i, s i = true ↔ v.abv (g i) ≠ 1 := fun _ => decide_eq_true_iff
  have he : step v.place ≤ ∑ i, ord v.place (g i) :=
    (step_le_ord v (Nat.zero_lt_of_lt (h.hit j).large) hj).trans
      (single_le_sum (f := fun i => ord v.place (g i)) (fun _ _ => ord_nat v _) (mem_univ j))
  refine ⟨some s, ?_⟩
  rw [gain, (h.smooth (some s)).log_jac, le_sub_iff_add_le]
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => ord_nat v _)
  refine (add_le_add le_rfl ((penalty_le _ _).trans he)).trans ?_
  rw [← two_mul, mul_sum]
  exact sum_le_sum fun i _ => h.test v s hs i

theorem Sample.bound (h : Sample p c x b g) {H R : ℝ} (hh : Inside H x)
    (hr : ∀ j, |(gap x c j : ℝ)| ≤ R) (he : Estimate (family p c) H x) :
    (Fintype.card ι - 1 : ℝ) * log b + ∑ j, log (g j) ≤
      (Fintype.card σ * log H + Fintype.card ι * log R) + log H := by
  classical
  apply compare b g he h.smooth _ (fun v => ⟨none, h.arch v hh hr⟩)
  intro v
  by_cases hvb : v.abv b = 1
  · rw [ord_unit hvb, mul_zero, zero_add]
    exact h.private_gain v
  exact ⟨none, h.common v hvb⟩

end SquarefreeBoxes
