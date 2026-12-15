import TruthMines.PolynomialPowerFree.Periodic

/-!
# Counting roots on average

Take the observation range to have length M^k. For every m ≤ M this
includes at least one full period modulo m^k. The weighted estimate
therefore recovers an almost linear bound for the sum of the numbers
of roots, including at the bad primes, without a lifting argument.
-/

open Filter Polynomial Real Finset

noncomputable section

namespace PolynomialPowerFree

def Prefix (a : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ s ⊆ Icc 1 M,
    ∑ m ∈ s, a m ≤ C * (M : ℝ) ^ (1+ε)

private lemma scaled_rho {F : ℤ[X]} (hn : F ≠ 0) {M m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ M)
    (l : ℕ) :
    (M : ℝ)^(l+1) * rho F (m^(l+1)) ≤
      2 * M * ((m : ℝ)^l * actual F (l+1) (M^(l+1)) m + (M : ℝ)^l * F.natDegree) := by
  have he := relative F (pow_pos hm (l+1)) (Nat.pow_le_pow_left hm' (l+1))
  have hh := raw_compare hn (l+1) (M^(l+1)) m
  rw [Nat.cast_pow, Nat.cast_pow] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hh.2 (by positivity)).trans ?_)
  rw [pow_succ (m : ℝ)]
  calc
    _ = 2 * m * ((m : ℝ)^l * actual F (l+1) (M^(l+1)) m + (m : ℝ)^l * F.natDegree) := by ring
    _ ≤ _ := by
      have ha := actual_nonneg F (l+1) (M^(l+1)) m
      gcongr

lemma sum_degree {M : ℕ} (l d : ℕ) {s : Finset ℕ} (hs : s ⊆ Icc 1 M) :
    ∑ _m ∈ s, (M : ℝ)^l * d ≤ (M : ℝ)^(l+1) * d := by
  have hc : #s ≤ M := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  rw [sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
  gcongr

theorem prefix_of_weighted {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (he : 0 < ε) : Prefix (fun m => rho F (m^(l+1))) ε := by
  let τ : ℝ := ε / ((l+1 : ℕ) : ℝ)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨C,hC,h⟩ := hw τ ht
  refine ⟨2 * (C + F.natDegree), by positivity, ?_⟩
  intro M hM s hs
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm' := zero_lt_one.trans_le hm
  let U := (M : ℝ)^(l+1)
  have hu : 0 < U := by unfold U; positivity
  have hh := h (M^(l+1)) l (Nat.one_le_pow _ _ hM) hl s
  rw [Nat.cast_pow, rpow_add hu, rpow_one, ← rpow_natCast_mul hm'.le,
    show ((l+1 : ℕ) : ℝ) * τ = ε from mul_div_cancel₀ _ (by positivity)] at hh
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sum]
  have hf := sum_le_sum (s := s) (fun m h => scaled_rho hn
    (mem_Icc.mp (hs h)).1 (mem_Icc.mp (hs h)).2 l)
  apply hf.trans
  rw [← mul_sum, sum_add_distrib]
  calc
    _ ≤ 2 * M * (C * (U * (M : ℝ)^ε) + U * F.natDegree) :=
      mul_le_mul_of_nonneg_left (add_le_add hh (sum_degree _ _ hs)) (by positivity)
    _ ≤ 2 * M * (C * (U * (M : ℝ)^ε) + U * F.natDegree * (M : ℝ)^ε) := by
      gcongr 2 * (M : ℝ) * (_ + ?_)
      exact le_mul_of_one_le_right (by positivity) (one_le_rpow hm he.le)
    _ = _ := by rw [rpow_add hm', rpow_one]; ring

end PolynomialPowerFree
