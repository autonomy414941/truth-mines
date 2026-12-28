module

public import TruthMines.Results.SquarefreeBoxes.Samples

/-! # The common modulus and the diameter of a cluster -/

@[expose] public section

open Real Finset NumberField TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

noncomputable section
namespace SquarefreeBoxes

variable {σ ι : Type} [Fintype σ] [Fintype ι]
  {p : Poly σ} {c : σ} {x : σ ⊕ ι → ℕ} {b : ℕ} {g : ι → ℕ}

lemma ord_one (v : Place ℚ) : ord v 1 = 0 := by simp [ord]

lemma ord_unit {v : FinPlace ℚ} {m : ℕ} (h : v.abv m = 1) : ord v.place m = 0 := by
  change -log (v.abv m) = _
  rw [h, log_one, neg_zero]

lemma Sample.differences (h : Sample p c x b g) (v : Place ℚ) :
    log (v.abv (jac (family p c (ι := ι) none) (point x))) =
      (∑ i, ord v (x (.inl i))) + ∑ j, ord v (gap x c j) := by
  rw [(h.smooth none).log_jac]
  simp [family, point_delta, derivative_delta, value_one, ord_one, point]

lemma Sample.common (h : Sample p c x b g) (v : FinPlace ℚ) (hvb : v.abv b ≠ 1) :
    (Fintype.card ι - 1 : ℝ) * ord v.place b + ∑ j, ord v.place (g j) ≤
      gain (family p c none) (point x) v.place := by
  have hu (j : ι) : v.abv (g j) = 1 := by
    simpa using unit_coprime v (Nat.isCoprime_iff_coprime.mpr (h.hit j).coprime) hvb
  have hz : (∑ j, ord v.place (g j)) = 0 := sum_eq_zero fun j _ => ord_unit (hu j)
  have he : (Fintype.card ι : ℝ) * ord v.place b ≤ ∑ j, ord v.place (gap x c j) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun j _ => ?_
    simpa only [Int.cast_natCast] using ord_dvd v (h.distinct j) (h.shared j)
  rw [gain, h.differences, hz, add_zero, sub_mul, one_mul]
  exact sub_le_sub
    (he.trans (le_add_of_nonneg_left (sum_nonneg fun i _ => ord_nat v _)))
    ((penalty_le _ _).trans (step_le_ord v h.mod_pos hvb))

lemma Sample.arch (h : Sample p c x b g) (v : InfinitePlace ℚ) {H R : ℝ}
    (hh : Inside H x) (hr : ∀ j, |(gap x c j : ℝ)| ≤ R) :
    -(Fintype.card σ * log H + Fintype.card ι * log R) ≤
      gain (family p c none) (point x) (.inf v) := by
  have hp : penalty (.inf v) (chart (family p c none) (point x)) = 0 :=
    (penalty_le _ _).antisymm (penalty_nonneg _ _)
  rw [gain, h.differences, hp, sub_zero, neg_add]
  apply add_le_add
  · rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [ord, at_infinity, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact neg_le_neg (log_le_log (Nat.cast_pos.mpr (h.pos _)) (hh _).2)
  · rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [ord, at_infinity, Rat.cast_intCast]
    exact neg_le_neg (log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr (h.distinct j))) (hr j))

end SquarefreeBoxes
